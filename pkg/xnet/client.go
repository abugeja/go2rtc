package xnet

import (
	"bufio"
	"context"
	"errors"
	"io"
	"math"
	"net"
	"net/http"
	"net/url"
	"strings"
	"sync"
	"time"

	"github.com/AlexxIT/go2rtc/pkg/core"
)

// Do sends an HTTP/1.1 request on a dedicated connection, reusing it for
// authentication and same-origin redirects when possible.
// Closing the response body closes the connection.
func Do(req *http.Request) (*http.Response, error) {
	res, _, err := Open(req)
	return res, err
}

// maxRedirects limits the number of consecutive redirects,
// matching the default behavior of net/http.
const maxRedirects = 10

// Open is like Do but also returns the underlying connection, including
// any bytes buffered while reading the response headers.
// Use either the response body or the connection for reading, not both.
func Open(req *http.Request) (*http.Response, net.Conn, error) {
	if req == nil || req.URL == nil {
		return nil, nil, errors.New("http: missing request URL")
	}

	req = req.Clone(req.Context())
	if req.Header == nil {
		req.Header = make(http.Header)
	}
	if req.Method == "" {
		req.Method = http.MethodGet
	}

	var res *http.Response
	var c *httpConn
	var err error

	// Follow redirects before returning ownership of the final connection.
redirects:
	for i := 0; ; i++ {
		res, c, err = doRequest(req, c)
		if err != nil {
			return nil, nil, err
		}

		location := res.Header.Get("Location")
		if location == "" {
			break redirects
		}

		method := req.Method
		switch res.StatusCode {
		case 301, 302, 303:
			// Follow net/http behavior: redirect to GET, except for HEAD.
			if method != http.MethodGet && method != http.MethodHead {
				method = http.MethodGet
			}
		case 307, 308:
			// Preserve the original method and body. Do not follow the redirect
			// if the request body cannot be replayed.
			if hasBody(req) && req.GetBody == nil {
				break redirects
			}
		default:
			break redirects
		}

		if i == maxRedirects-1 {
			_ = c.Close()
			return nil, nil, errors.New("http: too many redirects")
		}

		u, err := req.URL.Parse(location)
		if err != nil {
			_ = c.Close()
			return nil, nil, err
		}

		next := req.Clone(req.Context())
		next.URL = u
		next.Method = method
		next.Host = ""

		// Never forward credentials or an insecure TLS policy to a different host.
		if !shouldCopyHeaderOnRedirect(req.URL, u) {
			if u.Scheme == "httpx" {
				u.Scheme = "https"
			}
			next.URL.User = nil
			next.Header.Del("Authorization")
		} else if u.User == nil {
			next.URL.User = req.URL.User
		}

		// A Digest header is tied to the method and request URI.
		if strings.HasPrefix(strings.ToLower(next.Header.Get("Authorization")), "digest ") {
			next.Header.Del("Authorization")
		}

		if res.StatusCode != 307 && res.StatusCode != 308 {
			next.Body = nil
			next.GetBody = nil
			next.ContentLength = 0
			next.TransferEncoding = nil
			next.Trailer = nil
			next.Header.Del("Content-Length")
			next.Header.Del("Transfer-Encoding")
			next.Header.Del("Trailer")
			next.Header.Del("Content-Type")
		} else if err = rewindBody(next); err != nil {
			_ = c.Close()
			return nil, nil, err
		}

		if sameOrigin(req.URL, u) {
			c = reuseConn(res, c)
		} else {
			_ = c.Close()
			c = nil
		}

		req = next
	}

	// Only the final response is exposed to the caller.
	if err = c.SetDeadline(time.Time{}); err != nil {
		_ = c.Close()
		return nil, nil, err
	}
	if res.StatusCode == http.StatusSwitchingProtocols {
		res.Body = c
	} else {
		res.Body = &httpBody{Reader: res.Body, conn: c}
	}
	return res, c, nil
}

func doRequest(req *http.Request, c *httpConn) (*http.Response, *httpConn, error) {
	// Send the first request without automatic authentication.
	res, c, err := roundTrip(req, c)
	if err != nil {
		return nil, nil, err
	}

	if res.StatusCode == http.StatusUnauthorized && req.URL.User != nil {
		wire, err := authRequest(req, res)
		if err != nil {
			_ = c.Close()
			return nil, nil, err
		}

		return roundTrip(wire, reuseConn(res, c))
	}

	return res, c, nil
}

func authRequest(req *http.Request, res *http.Response) (*http.Request, error) {
	user := req.URL.User
	wire := req.Clone(req.Context())

	challenge := res.Header.Get("WWW-Authenticate")
	scheme, _, _ := strings.Cut(challenge, " ")

	switch strings.ToLower(scheme) {
	case "basic":
		password, _ := user.Password()
		wire.SetBasicAuth(user.Username(), password)

	case "digest":
		header, err := DigestAuth(req.Method, req.URL.RequestURI(), user, challenge)
		if err != nil {
			return nil, err
		}
		wire.Header.Set("Authorization", header)

	default:
		return nil, errors.New("http: unsupported auth: " + challenge)
	}

	if err := rewindBody(wire); err != nil {
		return nil, err
	}

	return wire, nil
}

// reuseConn keeps a connection only after the entire intermediate body is read.
// The exchange deadline remains active, and draining is bounded to 1 MiB.
func reuseConn(res *http.Response, c *httpConn) *httpConn {
	if !res.Close && !res.Request.Close && !hasConnectionClose(res.Request.Header) {
		if _, err := io.CopyN(io.Discard, res.Body, (1<<20)+1); err == io.EOF {
			if res.Body.Close() == nil {
				return c
			}
		}
	}

	_ = c.Close()
	return nil
}

func hasConnectionClose(header http.Header) bool {
	for _, value := range header.Values("Connection") {
		for _, token := range strings.Split(value, ",") {
			if strings.EqualFold(strings.TrimSpace(token), "close") {
				return true
			}
		}
	}
	return false
}

func sameOrigin(a, b *url.URL) bool {
	return a.Scheme == b.Scheme && shouldCopyHeaderOnRedirect(a, b) && defaultPort(a) == defaultPort(b)
}

func dialHTTP(req *http.Request) (*httpConn, error) {
	switch req.URL.Scheme {
	case "http", "https", "httpx":
	default:
		if req.Body != nil {
			_ = req.Body.Close()
		}
		return nil, errors.New("http: unsupported scheme: " + req.URL.Scheme)
	}

	conn, err := DialContext(req.Context(), req.URL, core.ConnDialTimeout)
	if err != nil {
		if req.Body != nil {
			_ = req.Body.Close()
		}
		return nil, err
	}

	// Limit response headers, but not the media stream that follows them.
	limit := &io.LimitedReader{R: conn, N: 1 << 20}
	c := &httpConn{Conn: &Conn{Conn: conn, Reader: bufio.NewReader(limit)}, limit: limit}
	c.stop = context.AfterFunc(req.Context(), func() { _ = conn.Close() })

	return c, nil
}

func roundTrip(req *http.Request, c *httpConn) (*http.Response, *httpConn, error) {
	var err error
	if c == nil {
		if c, err = dialHTTP(req); err != nil {
			return nil, nil, err
		}
	}

	c.limit.N = 1 << 20
	conn := c.Conn.Conn

	// Bound the HTTP exchange, including draining an intermediate response.
	if err = conn.SetDeadline(time.Now().Add(core.ConnDialTimeout)); err != nil {
		if req.Body != nil {
			_ = req.Body.Close()
		}
		_ = c.Close()
		return nil, nil, err
	}

	if err = writeRequest(conn, req); err != nil {
		_ = c.Close()
		if ctxErr := req.Context().Err(); ctxErr != nil {
			err = ctxErr
		}
		return nil, nil, err
	}

	for {
		res, err := http.ReadResponse(c.Reader, req)
		if err != nil {
			_ = c.Close()
			if ctxErr := req.Context().Err(); ctxErr != nil {
				err = ctxErr
			}
			return nil, nil, err
		}

		// Skip informational responses, except a protocol upgrade.
		if res.StatusCode >= 100 && res.StatusCode < 200 && res.StatusCode != 101 {
			continue
		}

		c.limit.N = math.MaxInt64
		return res, c, nil
	}
}

// writeRequest closes a blocked request body on context cancellation.
// Closing the socket alone cannot interrupt a read from an io.PipeReader.
func writeRequest(conn net.Conn, req *http.Request) error {
	if !hasBody(req) || req.Context().Done() == nil {
		return req.Write(conn)
	}

	// Request.Write also closes the body, so both paths must share one Close.
	body := &requestBody{Reader: req.Body, close: sync.OnceValue(req.Body.Close)}
	wire := req.WithContext(req.Context())
	wire.Body = body

	stop := context.AfterFunc(req.Context(), func() { _ = body.Close() })
	defer stop()

	return wire.Write(conn)
}

type requestBody struct {
	io.Reader
	close func() error
}

func (b *requestBody) Close() error {
	return b.close()
}

func shouldCopyHeaderOnRedirect(a, b *url.URL) bool {
	return strings.EqualFold(a.Hostname(), b.Hostname())
}

func hasBody(req *http.Request) bool {
	return req.Body != nil && req.Body != http.NoBody
}

func rewindBody(req *http.Request) error {
	if !hasBody(req) {
		return nil
	}
	if req.GetBody == nil {
		return errors.New("http: request body cannot be replayed")
	}

	body, err := req.GetBody()
	if err == nil {
		req.Body = body
	}
	return err
}

// httpConn associates the lifetime of a dedicated connection with its request.
type httpConn struct {
	*Conn
	limit *io.LimitedReader
	stop  func() bool
}

func (c *httpConn) Close() error {
	c.stop()
	return c.Conn.Close()
}

// httpBody preserves HTTP framing while exposing connection deadlines.
type httpBody struct {
	io.Reader
	conn *httpConn
}

func (b *httpBody) SetDeadline(t time.Time) error {
	return b.conn.SetDeadline(t)
}

func (b *httpBody) SetReadDeadline(t time.Time) error {
	return b.conn.SetReadDeadline(t)
}

func (b *httpBody) Close() error {
	// Do not drain a potentially endless HTTP stream.
	return b.conn.Close()
}
