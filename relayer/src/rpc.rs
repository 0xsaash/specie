//! Specie node JSON-RPC client for the Bridge-IN relayer (BRIDGE-IN-RELAYER.md sections 7 and 8.1).
//! Uses only mainnet-available methods: getbridgeeligibility, getreleasemempool,
//! sendreleasebatch, and optional verifyreleasebatch diagnostics.
//! HTTP/1.1 over TcpStream with cookie or Basic auth and transport-only endpoint failover.

use std::collections::HashSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use serde_json::{json, Value};
use specie_prover::poseidon2_w24::Word12;

use crate::wire::{batch_id_to_hex, compute_batch_id, hex_to_word, word_to_hex};

/// Maximum nullifiers accepted in one getbridgeeligibility RPC call.
pub const MAX_ELIGIBILITY_CHUNK: usize = 256;

/// Maximum total HTTP response header bytes read from a node RPC endpoint.
pub const MAX_RPC_HEADER_BYTES: usize = 64 * 1024;

/// Maximum HTTP response header lines read from a node RPC endpoint.
pub const MAX_RPC_HEADER_LINES: usize = 128;

/// Maximum HTTP response body bytes accepted from a node RPC endpoint (matches node http_client.h).
pub const MAX_RPC_BODY_BYTES: usize = 16 * 1024 * 1024;

/// Maximum length of a single chunk-size or trailer line in chunked transfer encoding.
const MAX_CHUNK_LINE_BYTES: usize = 1024;

#[derive(Debug, Clone)]
pub struct BridgeEligibility {
    pub chain: String,
    pub tip_hash: String,
    pub tip_height: i64,
    pub finality_floor: i64,
    pub next_height: u64,
    pub release_height_eligible: bool,
    pub registered: bool,
    pub vk_commit: Option<Word12>,
    pub burn_contract: Option<Word12>,
    pub anchor: Option<Word12>,
    pub balance: u64,
    pub release_fee_bps: u64,
    pub nullifiers_spent: Vec<bool>,
}

#[derive(Debug, Clone)]
pub struct ReleaseMempoolInfo {
    pub tip_hash: String,
    pub size: usize,
    pub batch_ids: HashSet<String>,
}

#[derive(Debug, Clone)]
pub struct SendReleaseBatchResponse {
    pub batch_id: String,
    pub b_cnt: u32,
    pub total_gross: u64,
    pub total_fee: u64,
    pub already_in_pool: bool,
}

#[derive(Debug, Clone)]
pub enum RpcError {
    Transport(String),
    Protocol(String),
    RpcFault {
        code: i64,
        message: String,
        data: Option<Value>,
    },
}

impl RpcError {
    /// True if this sendreleasebatch fault is permanent (retryable=false or code -22).
    pub fn is_permanent_batch_reject(&self) -> bool {
        match self {
            Self::RpcFault { code, data, .. } => {
                if let Some(retryable) = data
                    .as_ref()
                    .and_then(|d| d.get("retryable"))
                    .and_then(|v| v.as_bool())
                {
                    !retryable
                } else {
                    *code == -22
                }
            }
            Self::Transport(_) | Self::Protocol(_) => false,
        }
    }
}

impl std::fmt::Display for RpcError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Transport(s) => write!(f, "RPC transport error: {s}"),
            Self::Protocol(s) => write!(f, "RPC protocol error: {s}"),
            Self::RpcFault { code, message, .. } => write!(f, "RPC error {code}: {message}"),
        }
    }
}

impl std::error::Error for RpcError {}

/// Node RPC surface implemented by HttpNodeRpc and by in-memory mocks in tests.
pub trait NodeRpc {
    fn get_bridge_eligibility(
        &self,
        chain_id: &Word12,
        nfs: &[Word12],
    ) -> Result<BridgeEligibility, RpcError>;

    fn get_release_mempool(&self) -> Result<ReleaseMempoolInfo, RpcError>;

    fn send_release_batch(&self, raw_bytes: &[u8]) -> Result<SendReleaseBatchResponse, RpcError>;

    fn verify_release_batch(&self, raw_bytes: &[u8]) -> Result<Value, RpcError>;

    fn get_block_hash(&self, height: i64) -> Result<String, RpcError>;
}

/// One specied JSON-RPC endpoint: host, path, and optional cookie or Basic auth.
#[derive(Debug, Clone)]
pub struct RpcEndpoint {
    pub host_port: String,
    pub path: String,
    pub cookie_path: Option<PathBuf>,
    pub basic_auth_userpass: Option<String>,
}

impl RpcEndpoint {
    /// Parse http://host:port[/path] or host:port into an RpcEndpoint.
    pub fn from_url(url: &str, cookie_path: Option<PathBuf>, userpass: Option<String>) -> Result<Self, String> {
        let stripped = url
            .strip_prefix("http://")
            .unwrap_or(url);
        if stripped.starts_with("https://") {
            return Err("HTTPS URLs are not supported directly; front with a local loopback proxy".to_string());
        }
        let (host_port, path) = match stripped.find('/') {
            Some(idx) => (stripped[..idx].to_string(), stripped[idx..].to_string()),
            None => (stripped.to_string(), "/".to_string()),
        };
        if host_port.is_empty() {
            return Err(format!("empty host in RPC URL '{url}'"));
        }
        Ok(Self {
            host_port,
            path,
            cookie_path,
            basic_auth_userpass: userpass,
        })
    }

    fn auth_header(&self) -> Result<Option<String>, RpcError> {
        if let Some(ref up) = self.basic_auth_userpass {
            return Ok(Some(format!("Basic {}", base64_encode(up.as_bytes()))));
        }
        if let Some(ref p) = self.cookie_path {
            let cookie = std::fs::read_to_string(p)
                .map_err(|e| RpcError::Transport(format!("failed to read RPC cookie {}: {e}", p.display())))?;
            let trimmed = cookie.trim();
            return Ok(Some(format!("Basic {}", base64_encode(trimmed.as_bytes()))));
        }
        Ok(None)
    }
}

/// HTTP/1.1 JSON-RPC client with cookie or Basic auth and transport failover.
#[derive(Debug, Clone)]
pub struct HttpNodeRpc {
    endpoints: Vec<RpcEndpoint>,
    timeout: Duration,
}

impl HttpNodeRpc {
    pub fn new(endpoints: Vec<RpcEndpoint>, timeout: Duration) -> Result<Self, String> {
        if endpoints.is_empty() {
            return Err("at least one RPC endpoint is required".to_string());
        }
        Ok(Self { endpoints, timeout })
    }

    fn call_endpoint(&self, ep: &RpcEndpoint, method: &str, params: Value) -> Result<Value, RpcError> {
        let body = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": method,
            "params": params,
        }))
        .map_err(|e| RpcError::Protocol(format!("serialize request: {e}")))?;

        let mut stream = TcpStream::connect(&ep.host_port)
            .map_err(|e| RpcError::Transport(format!("connect {}: {e}", ep.host_port)))?;
        let _ = stream.set_read_timeout(Some(self.timeout));
        let _ = stream.set_write_timeout(Some(self.timeout));

        let mut req = format!(
            "POST {} HTTP/1.1\r\nHost: {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n",
            ep.path,
            ep.host_port,
            body.len()
        );
        if let Some(auth) = ep.auth_header()? {
            req.push_str(&format!("Authorization: {auth}\r\n"));
        }
        req.push_str("\r\n");

        stream
            .write_all(req.as_bytes())
            .and_then(|_| stream.write_all(&body))
            .and_then(|_| stream.flush())
            .map_err(|e| RpcError::Transport(format!("write {}: {e}", ep.host_port)))?;

        let deadline = Instant::now() + self.timeout;
        let mut reader = BufReader::new(DeadlineReader { inner: stream, deadline });
        let status_line = read_bounded_line(&mut reader, 4096, deadline, "read status", &ep.host_port)?;
        if status_line.is_empty() {
            return Err(RpcError::Transport(format!("empty HTTP response from {}", ep.host_port)));
        }
        let status_code = parse_http_status_code(&status_line).ok_or_else(|| {
            RpcError::Transport(format!(
                "malformed HTTP status line from {}: {:?}",
                ep.host_port,
                status_line.trim()
            ))
        })?;

        let mut content_length: Option<usize> = None;
        let mut chunked = false;
        let mut header_bytes: usize = status_line.len();
        let mut header_lines: usize = 0;
        loop {
            let line = read_bounded_line(&mut reader, 8192, deadline, "read header", &ep.host_port)?;
            if line.is_empty() || line == "\r\n" || line == "\n" {
                break;
            }
            header_lines += 1;
            header_bytes = header_bytes.saturating_add(line.len());
            if header_lines > MAX_RPC_HEADER_LINES || header_bytes > MAX_RPC_HEADER_BYTES {
                return Err(RpcError::Transport(format!(
                    "HTTP response headers from {} exceed cap",
                    ep.host_port
                )));
            }
            if let Some((k, v)) = line.split_once(':') {
                let kl = k.trim().to_ascii_lowercase();
                let vl = v.trim();
                if kl == "content-length" {
                    if content_length.is_some() {
                        return Err(RpcError::Transport(format!(
                            "duplicate Content-Length header from {}",
                            ep.host_port
                        )));
                    }
                    let parsed = vl.parse::<usize>().map_err(|_| {
                        RpcError::Transport(format!(
                            "invalid Content-Length '{}' from {}",
                            vl, ep.host_port
                        ))
                    })?;
                    if parsed > MAX_RPC_BODY_BYTES {
                        return Err(RpcError::Transport(format!(
                            "Content-Length {} from {} exceeds cap {}",
                            parsed, ep.host_port, MAX_RPC_BODY_BYTES
                        )));
                    }
                    content_length = Some(parsed);
                } else if kl == "transfer-encoding" && vl.to_ascii_lowercase().contains("chunked") {
                    chunked = true;
                }
            }
        }
        if chunked && content_length.is_some() {
            return Err(RpcError::Transport(format!(
                "ambiguous chunked + Content-Length response from {}",
                ep.host_port
            )));
        }

        let resp_bytes = if chunked {
            read_chunked_body(&mut reader, MAX_RPC_BODY_BYTES, deadline, &ep.host_port)?
        } else if let Some(len) = content_length {
            read_exact_bounded(&mut reader, len, deadline, &ep.host_port)?
        } else {
            read_to_eof_bounded(&mut reader, MAX_RPC_BODY_BYTES, deadline, &ep.host_port)?
        };

        let val: Value = match serde_json::from_slice(&resp_bytes) {
            Ok(v) => v,
            Err(e) => {
                if !(200..=299).contains(&status_code) {
                    return Err(RpcError::Transport(format!(
                        "HTTP {} from {} with non-JSON body: {e}",
                        status_code, ep.host_port
                    )));
                }
                return Err(RpcError::Protocol(format!(
                    "invalid JSON response ({status_line:?}): {e}"
                )));
            }
        };

        if let Some(err) = val.get("error").filter(|e| !e.is_null()) {
            let code = err.get("code").and_then(|c| c.as_i64()).unwrap_or(-1);
            let message = err
                .get("message")
                .and_then(|m| m.as_str())
                .unwrap_or("unknown RPC error")
                .to_string();
            let data = err.get("data").cloned();
            return Err(RpcError::RpcFault { code, message, data });
        }

        if !(200..=299).contains(&status_code) {
            return Err(RpcError::Transport(format!(
                "HTTP {} from {} without RPC error object",
                status_code, ep.host_port
            )));
        }

        val.get("result")
            .cloned()
            .ok_or_else(|| RpcError::Protocol("missing 'result' field in JSON-RPC response".to_string()))
    }

    /// Call method on endpoints in order; failover only on transport errors.
    pub fn call(&self, method: &str, params: Value) -> Result<Value, RpcError> {
        let mut last_err = None;
        for ep in &self.endpoints {
            match self.call_endpoint(ep, method, params.clone()) {
                Ok(v) => return Ok(v),
                Err(e @ RpcError::Transport(_)) => {
                    last_err = Some(e);
                    continue;
                }
                Err(other) => return Err(other),
            }
        }
        Err(last_err.unwrap_or_else(|| RpcError::Transport("no endpoints configured".to_string())))
    }
}

impl NodeRpc for HttpNodeRpc {
    fn get_bridge_eligibility(
        &self,
        chain_id: &Word12,
        nfs: &[Word12],
    ) -> Result<BridgeEligibility, RpcError> {
        let nf_hexes: Vec<String> = nfs.iter().map(word_to_hex).collect();
        let v = self.call("getbridgeeligibility", json!([word_to_hex(chain_id), nf_hexes]))?;

        let str_field = |k: &str| -> Result<String, RpcError> {
            v.get(k)
                .and_then(|x| x.as_str())
                .map(|s| s.to_string())
                .ok_or_else(|| RpcError::Protocol(format!("getbridgeeligibility: missing string '{k}'")))
        };
        let u64_field = |k: &str| -> Result<u64, RpcError> {
            v.get(k)
                .and_then(|x| x.as_u64())
                .ok_or_else(|| RpcError::Protocol(format!("getbridgeeligibility: missing u64 '{k}'")))
        };
        let bool_field = |k: &str| -> Result<bool, RpcError> {
            v.get(k)
                .and_then(|x| x.as_bool())
                .ok_or_else(|| RpcError::Protocol(format!("getbridgeeligibility: missing bool '{k}'")))
        };

        let registered = bool_field("registered")?;
        let opt_word = |k: &str| -> Result<Option<Word12>, RpcError> {
            let s = v.get(k).and_then(|x| x.as_str()).unwrap_or("");
            if s.is_empty() {
                Ok(None)
            } else {
                hex_to_word(s)
                    .map(Some)
                    .map_err(|e| RpcError::Protocol(format!("getbridgeeligibility.{k}: {e}")))
            }
        };

        let spent_arr = v
            .get("nullifiers_spent")
            .and_then(|x| x.as_array())
            .ok_or_else(|| RpcError::Protocol("getbridgeeligibility: missing nullifiers_spent array".to_string()))?;
        let mut nullifiers_spent = Vec::with_capacity(spent_arr.len());
        for b in spent_arr {
            nullifiers_spent.push(
                b.as_bool()
                    .ok_or_else(|| RpcError::Protocol("nullifiers_spent element not bool".to_string()))?,
            );
        }
        if nullifiers_spent.len() != nfs.len() {
            return Err(RpcError::Protocol(format!(
                "nullifiers_spent length {} != requested {}",
                nullifiers_spent.len(),
                nfs.len()
            )));
        }

        Ok(BridgeEligibility {
            chain: str_field("chain")?,
            tip_hash: str_field("tip_hash")?,
            tip_height: v
                .get("tip_height")
                .and_then(|x| x.as_i64())
                .ok_or_else(|| RpcError::Protocol("missing tip_height".to_string()))?,
            finality_floor: v
                .get("finality_floor")
                .and_then(|x| x.as_i64())
                .unwrap_or(0),
            next_height: u64_field("next_height")?,
            release_height_eligible: bool_field("release_height_eligible")?,
            registered,
            vk_commit: if registered { opt_word("vk_commit")? } else { None },
            burn_contract: if registered { opt_word("burn_contract")? } else { None },
            anchor: if registered { opt_word("anchor")? } else { None },
            balance: u64_field("balance")?,
            release_fee_bps: u64_field("release_fee_bps")?,
            nullifiers_spent,
        })
    }

    fn get_release_mempool(&self) -> Result<ReleaseMempoolInfo, RpcError> {
        let v = self.call("getreleasemempool", json!([]))?;
        let tip_hash = v
            .get("tip_hash")
            .and_then(|x| x.as_str())
            .ok_or_else(|| RpcError::Protocol("getreleasemempool: missing string 'tip_hash'".to_string()))?
            .to_string();
        let size_u64 = v
            .get("size")
            .and_then(|x| x.as_u64())
            .ok_or_else(|| RpcError::Protocol("getreleasemempool: missing u64 'size'".to_string()))?;
        let size = usize::try_from(size_u64)
            .map_err(|_| RpcError::Protocol("getreleasemempool: 'size' overflows usize".to_string()))?;
        let arr = v
            .get("batches")
            .and_then(|x| x.as_array())
            .ok_or_else(|| RpcError::Protocol("getreleasemempool: missing array 'batches'".to_string()))?;
        let mut batch_ids = HashSet::with_capacity(arr.len());
        for row in arr {
            let bid = row
                .get("batch_id")
                .and_then(|x| x.as_str())
                .ok_or_else(|| RpcError::Protocol("getreleasemempool: batch entry missing string 'batch_id'".to_string()))?;
            batch_ids.insert(bid.to_string());
        }
        Ok(ReleaseMempoolInfo {
            tip_hash,
            size,
            batch_ids,
        })
    }

    fn send_release_batch(&self, raw_bytes: &[u8]) -> Result<SendReleaseBatchResponse, RpcError> {
        let v = self.call("sendreleasebatch", json!([hex::encode(raw_bytes)]))?;
        let batch_id = v
            .get("batch_id")
            .and_then(|x| x.as_str())
            .ok_or_else(|| RpcError::Protocol("sendreleasebatch: missing string 'batch_id'".to_string()))?
            .to_string();
        let expected_batch_id = batch_id_to_hex(&compute_batch_id(raw_bytes));
        if !batch_id.eq_ignore_ascii_case(&expected_batch_id) {
            return Err(RpcError::Protocol(format!(
                "sendreleasebatch: returned batch_id '{}' != expected '{}'",
                batch_id, expected_batch_id
            )));
        }
        let b_cnt_u64 = v
            .get("b_cnt")
            .and_then(|x| x.as_u64())
            .ok_or_else(|| RpcError::Protocol("sendreleasebatch: missing u64 'b_cnt'".to_string()))?;
        let b_cnt = u32::try_from(b_cnt_u64)
            .map_err(|_| RpcError::Protocol("sendreleasebatch: 'b_cnt' overflows u32".to_string()))?;
        let total_gross = v
            .get("total_gross")
            .and_then(|x| x.as_u64())
            .ok_or_else(|| RpcError::Protocol("sendreleasebatch: missing u64 'total_gross'".to_string()))?;
        let total_fee = v
            .get("total_fee")
            .and_then(|x| x.as_u64())
            .ok_or_else(|| RpcError::Protocol("sendreleasebatch: missing u64 'total_fee'".to_string()))?;
        let already_in_pool = v
            .get("already_in_pool")
            .and_then(|x| x.as_bool())
            .ok_or_else(|| RpcError::Protocol("sendreleasebatch: missing bool 'already_in_pool'".to_string()))?;
        Ok(SendReleaseBatchResponse {
            batch_id,
            b_cnt,
            total_gross,
            total_fee,
            already_in_pool,
        })
    }

    fn verify_release_batch(&self, raw_bytes: &[u8]) -> Result<Value, RpcError> {
        self.call("verifyreleasebatch", json!([hex::encode(raw_bytes)]))
    }

    fn get_block_hash(&self, height: i64) -> Result<String, RpcError> {
        let v = self.call("getblockhash", json!([height]))?;
        v.as_str()
            .map(ToString::to_string)
            .ok_or_else(|| RpcError::Protocol("getblockhash: expected hex string".to_string()))
    }
}

fn parse_http_status_code(status_line: &str) -> Option<u16> {
    let mut parts = status_line.split_whitespace();
    let proto = parts.next()?;
    if !proto.starts_with("HTTP/") {
        return None;
    }
    let code_str = parts.next()?;
    if code_str.len() != 3 || !code_str.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    code_str.parse::<u16>().ok()
}

struct DeadlineReader {
    inner: TcpStream,
    deadline: Instant,
}

impl Read for DeadlineReader {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let now = Instant::now();
        if now >= self.deadline {
            return Err(std::io::Error::new(
                std::io::ErrorKind::TimedOut,
                "total HTTP response deadline exceeded",
            ));
        }
        let rem = self.deadline.saturating_duration_since(now);
        let _ = self.inner.set_read_timeout(Some(rem.max(Duration::from_millis(1))));
        self.inner.read(buf)
    }
}

fn check_deadline(deadline: Instant, host_port: &str) -> Result<(), RpcError> {
    if Instant::now() >= deadline {
        return Err(RpcError::Transport(format!(
            "total HTTP response deadline exceeded from {host_port}"
        )));
    }
    Ok(())
}

fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    max_bytes: usize,
    deadline: Instant,
    stage: &str,
    host_port: &str,
) -> Result<String, RpcError> {
    let mut raw = Vec::new();
    loop {
        check_deadline(deadline, host_port)?;
        let avail = reader
            .fill_buf()
            .map_err(|e| RpcError::Transport(format!("{stage} {host_port}: {e}")))?;
        if avail.is_empty() {
            break;
        }
        if let Some(pos) = avail.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if raw.len().saturating_add(take) > max_bytes {
                return Err(RpcError::Transport(format!(
                    "{stage} from {host_port} exceeds line cap {max_bytes}"
                )));
            }
            raw.extend_from_slice(&avail[..take]);
            reader.consume(take);
            break;
        }
        let take = avail.len();
        if raw.len().saturating_add(take) > max_bytes {
            return Err(RpcError::Transport(format!(
                "{stage} from {host_port} exceeds line cap {max_bytes}"
            )));
        }
        raw.extend_from_slice(avail);
        reader.consume(take);
    }
    String::from_utf8(raw).map_err(|e| {
        RpcError::Transport(format!("{stage} from {host_port} invalid UTF-8: {e}"))
    })
}

fn read_exact_bounded<R: Read>(
    reader: &mut R,
    len: usize,
    deadline: Instant,
    host_port: &str,
) -> Result<Vec<u8>, RpcError> {
    let mut out = Vec::with_capacity(len.min(64 * 1024));
    let mut scratch = [0u8; 8192];
    let mut remaining = len;
    while remaining > 0 {
        check_deadline(deadline, host_port)?;
        let want = remaining.min(scratch.len());
        let n = reader
            .read(&mut scratch[..want])
            .map_err(|e| RpcError::Transport(format!("read body {host_port}: {e}")))?;
        if n == 0 {
            return Err(RpcError::Transport(format!(
                "truncated HTTP body from {host_port}: got {} of {} bytes",
                out.len(),
                len
            )));
        }
        out.extend_from_slice(&scratch[..n]);
        remaining -= n;
    }
    Ok(out)
}

fn read_to_eof_bounded<R: Read>(
    reader: &mut R,
    max_bytes: usize,
    deadline: Instant,
    host_port: &str,
) -> Result<Vec<u8>, RpcError> {
    let mut out = Vec::new();
    let mut scratch = [0u8; 8192];
    loop {
        check_deadline(deadline, host_port)?;
        let n = reader
            .read(&mut scratch)
            .map_err(|e| RpcError::Transport(format!("read eof {host_port}: {e}")))?;
        if n == 0 {
            break;
        }
        if out.len().saturating_add(n) > max_bytes {
            return Err(RpcError::Transport(format!(
                "EOF HTTP body from {host_port} exceeds cap {max_bytes}"
            )));
        }
        out.extend_from_slice(&scratch[..n]);
    }
    Ok(out)
}

fn read_chunked_body<R: BufRead>(
    reader: &mut R,
    max_bytes: usize,
    deadline: Instant,
    host_port: &str,
) -> Result<Vec<u8>, RpcError> {
    let mut out = Vec::new();
    loop {
        let size_line =
            read_bounded_line(reader, MAX_CHUNK_LINE_BYTES, deadline, "read chunk size", host_port)?;
        if size_line.is_empty() {
            return Err(RpcError::Transport(format!(
                "truncated chunked body from {host_port}"
            )));
        }
        let trimmed = size_line.trim().split(';').next().unwrap_or("").trim();
        if trimmed.is_empty() {
            return Err(RpcError::Transport(format!(
                "empty chunk size line from {host_port}"
            )));
        }
        let size = usize::from_str_radix(trimmed, 16).map_err(|e| {
            RpcError::Transport(format!("invalid chunk size '{trimmed}' from {host_port}: {e}"))
        })?;
        if size == 0 {
            // Drain bounded trailing headers until empty line.
            for _ in 0..=MAX_RPC_HEADER_LINES {
                let trailer = read_bounded_line(
                    reader,
                    MAX_CHUNK_LINE_BYTES,
                    deadline,
                    "read chunk trailer",
                    host_port,
                )?;
                if trailer.is_empty() || trailer == "\r\n" || trailer == "\n" {
                    break;
                }
            }
            break;
        }
        if size > max_bytes || out.len().checked_add(size).map_or(true, |tot| tot > max_bytes) {
            return Err(RpcError::Transport(format!(
                "chunked HTTP body from {host_port} exceeds cap {max_bytes}"
            )));
        }
        let chunk = read_exact_bounded(reader, size, deadline, host_port)?;
        out.extend_from_slice(&chunk);
        let mut crlf = [0u8; 2];
        reader
            .read_exact(&mut crlf)
            .map_err(|e| RpcError::Transport(format!("read chunk CRLF {host_port}: {e}")))?;
        if crlf != *b"\r\n" {
            return Err(RpcError::Transport(format!(
                "missing CRLF after chunk from {host_port}"
            )));
        }
    }
    Ok(out)
}

fn base64_encode(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(((input.len() + 2) / 3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((n >> 18) & 63) as usize] as char);
        out.push(TABLE[((n >> 12) & 63) as usize] as char);
        out.push(if chunk.len() > 1 {
            TABLE[((n >> 6) & 63) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            TABLE[(n & 63) as usize] as char
        } else {
            '='
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::TcpListener;
    use std::thread;

    fn serve_once(raw_response: Vec<u8>) -> RpcEndpoint {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let addr = listener.local_addr().expect("local_addr");
        thread::spawn(move || {
            if let Ok((mut stream, _)) = listener.accept() {
                let mut req_buf = [0u8; 4096];
                let _ = stream.read(&mut req_buf);
                let _ = stream.write_all(&raw_response);
                let _ = stream.flush();
            }
        });
        RpcEndpoint::from_url(&format!("http://{addr}/"), None, None).expect("endpoint")
    }

    fn ok_json_response(result: Value) -> Vec<u8> {
        let body = serde_json::to_vec(&json!({"jsonrpc": "2.0", "id": 1, "result": result}))
            .expect("json");
        format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n",
            body.len()
        )
        .into_bytes()
        .into_iter()
        .chain(body)
        .collect()
    }

    #[test]
    fn huge_content_length_fails_over_instead_of_aborting() {
        let bad = serve_once(
            b"HTTP/1.1 200 OK\r\nContent-Length: 1099511627776\r\n\r\n".to_vec(),
        );
        let good = serve_once(ok_json_response(json!({"ok": true})));
        let rpc = HttpNodeRpc::new(vec![bad, good], Duration::from_secs(5)).expect("rpc");
        let v = rpc.call("ping", json!([])).expect("should fail over to good endpoint");
        assert_eq!(v["ok"], json!(true));
    }

    #[test]
    fn u64_max_content_length_returns_transport_error() {
        let bad = serve_once(
            b"HTTP/1.1 200 OK\r\nContent-Length: 18446744073709551615\r\n\r\n".to_vec(),
        );
        let rpc = HttpNodeRpc::new(vec![bad], Duration::from_secs(5)).expect("rpc");
        match rpc.call("ping", json!([])) {
            Err(RpcError::Transport(msg)) => assert!(msg.contains("Content-Length"), "{msg}"),
            other => panic!("expected Transport error, got {other:?}"),
        }
    }

    #[test]
    fn duplicate_content_length_rejected_as_transport() {
        let bad = serve_once(
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\n{}".to_vec(),
        );
        let rpc = HttpNodeRpc::new(vec![bad], Duration::from_secs(5)).expect("rpc");
        match rpc.call("ping", json!([])) {
            Err(RpcError::Transport(msg)) => assert!(msg.contains("duplicate"), "{msg}"),
            other => panic!("expected Transport error, got {other:?}"),
        }
    }

    #[test]
    fn huge_chunk_size_fails_over_without_allocating() {
        let bad = serve_once(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nffffffffffffffff\r\n".to_vec(),
        );
        let good = serve_once(ok_json_response(json!(42)));
        let rpc = HttpNodeRpc::new(vec![bad, good], Duration::from_secs(5)).expect("rpc");
        let v = rpc.call("ping", json!([])).expect("should fail over to good endpoint");
        assert_eq!(v, json!(42));
    }

    #[test]
    fn chunked_over_body_cap_rejected() {
        let over = format!("{:x}", MAX_RPC_BODY_BYTES + 1);
        let raw = format!(
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n{over}\r\n"
        );
        let bad = serve_once(raw.into_bytes());
        let rpc = HttpNodeRpc::new(vec![bad], Duration::from_secs(5)).expect("rpc");
        match rpc.call("ping", json!([])) {
            Err(RpcError::Transport(msg)) => assert!(msg.contains("exceeds cap"), "{msg}"),
            other => panic!("expected Transport error, got {other:?}"),
        }
    }

    #[test]
    fn read_to_eof_bounded_rejects_oversized_body() {
        let data = vec![b'a'; 128];
        let mut slice = data.as_slice();
        let deadline = Instant::now() + Duration::from_secs(5);
        match read_to_eof_bounded(&mut slice, 64, deadline, "test") {
            Err(RpcError::Transport(msg)) => assert!(msg.contains("exceeds cap"), "{msg}"),
            other => panic!("expected Transport error, got {other:?}"),
        }
    }

    #[test]
    fn oversized_header_line_rejected() {
        let mut raw = b"HTTP/1.1 200 OK\r\nX-Pad: ".to_vec();
        raw.extend(std::iter::repeat(b'A').take(10_000));
        raw.extend_from_slice(b"\r\n\r\n{}");
        let bad = serve_once(raw);
        let rpc = HttpNodeRpc::new(vec![bad], Duration::from_secs(5)).expect("rpc");
        match rpc.call("ping", json!([])) {
            Err(RpcError::Transport(msg)) => assert!(msg.contains("line cap"), "{msg}"),
            other => panic!("expected Transport error, got {other:?}"),
        }
    }

    #[test]
    fn send_release_batch_checks_batch_id_and_required_fields() {
        let raw = b"synthetic-batch-bytes";
        let expected_id = batch_id_to_hex(&compute_batch_id(raw));

        // Mismatched batch_id rejected.
        let wrong_id = serve_once(ok_json_response(json!({
            "batch_id": "00".repeat(32),
            "b_cnt": 1,
            "total_gross": 100,
            "total_fee": 2,
            "already_in_pool": false
        })));
        let rpc_wrong = HttpNodeRpc::new(vec![wrong_id], Duration::from_secs(5)).expect("rpc");
        match rpc_wrong.send_release_batch(raw) {
            Err(RpcError::Protocol(msg)) => assert!(msg.contains("returned batch_id"), "{msg}"),
            other => panic!("expected Protocol error for mismatched batch_id, got {other:?}"),
        }

        // Missing required field rejected (no silent default).
        let missing = serve_once(ok_json_response(json!({
            "batch_id": expected_id,
            "b_cnt": 1,
            "total_fee": 2,
            "already_in_pool": false
        })));
        let rpc_missing = HttpNodeRpc::new(vec![missing], Duration::from_secs(5)).expect("rpc");
        match rpc_missing.send_release_batch(raw) {
            Err(RpcError::Protocol(msg)) => assert!(msg.contains("total_gross"), "{msg}"),
            other => panic!("expected Protocol error for missing total_gross, got {other:?}"),
        }

        // Valid chunked reply with matching batch_id succeeds.
        let body = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "result": {
                "batch_id": expected_id,
                "b_cnt": 2,
                "total_gross": 50000,
                "total_fee": 40,
                "already_in_pool": false
            }
        }))
        .expect("json");
        let mut chunked = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n".to_vec();
        chunked.extend_from_slice(format!("{:x}\r\n", body.len()).as_bytes());
        chunked.extend_from_slice(&body);
        chunked.extend_from_slice(b"\r\n0\r\n\r\n");
        let good = serve_once(chunked);
        let rpc_good = HttpNodeRpc::new(vec![good], Duration::from_secs(5)).expect("rpc");
        let resp = rpc_good.send_release_batch(raw).expect("valid chunked reply");
        assert_eq!(resp.batch_id, expected_id);
        assert_eq!(resp.b_cnt, 2);
        assert_eq!(resp.total_gross, 50000);
        assert_eq!(resp.total_fee, 40);
        assert!(!resp.already_in_pool);
    }

    #[test]
    fn get_release_mempool_requires_fields() {
        let missing = serve_once(ok_json_response(json!({"size": 0})));
        let rpc = HttpNodeRpc::new(vec![missing], Duration::from_secs(5)).expect("rpc");
        match rpc.get_release_mempool() {
            Err(RpcError::Protocol(msg)) => assert!(msg.contains("tip_hash"), "{msg}"),
            other => panic!("expected Protocol error for missing tip_hash, got {other:?}"),
        }
    }
}
