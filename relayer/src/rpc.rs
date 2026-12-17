//! Specie node JSON-RPC client for the Bridge-IN relayer (BRIDGE-IN-RELAYER.md sections 7 and 8.1).
//! Uses only mainnet-available methods: getbridgeeligibility, getreleasemempool,
//! sendreleasebatch, and optional verifyreleasebatch diagnostics.
//! HTTP/1.1 over TcpStream with cookie or Basic auth and transport-only endpoint failover.

use std::collections::HashSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::PathBuf;
use std::time::Duration;

use serde_json::{json, Value};
use specie_prover::poseidon2_w24::Word12;

use crate::wire::{hex_to_word, word_to_hex};

/// Maximum nullifiers accepted in one getbridgeeligibility RPC call.
pub const MAX_ELIGIBILITY_CHUNK: usize = 256;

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

        let mut reader = BufReader::new(stream);
        let mut status_line = String::new();
        reader
            .read_line(&mut status_line)
            .map_err(|e| RpcError::Transport(format!("read status {}: {e}", ep.host_port)))?;
        if status_line.is_empty() {
            return Err(RpcError::Transport(format!("empty HTTP response from {}", ep.host_port)));
        }

        let mut content_length: Option<usize> = None;
        let mut chunked = false;
        loop {
            let mut line = String::new();
            let n = reader
                .read_line(&mut line)
                .map_err(|e| RpcError::Transport(format!("read header {}: {e}", ep.host_port)))?;
            if n == 0 || line == "\r\n" || line == "\n" {
                break;
            }
            if let Some((k, v)) = line.split_once(':') {
                let kl = k.trim().to_ascii_lowercase();
                let vl = v.trim();
                if kl == "content-length" {
                    content_length = vl.parse::<usize>().ok();
                } else if kl == "transfer-encoding" && vl.to_ascii_lowercase().contains("chunked") {
                    chunked = true;
                }
            }
        }

        let resp_bytes = if chunked {
            read_chunked_body(&mut reader)?
        } else if let Some(len) = content_length {
            let mut buf = vec![0u8; len];
            reader
                .read_exact(&mut buf)
                .map_err(|e| RpcError::Transport(format!("read body {}: {e}", ep.host_port)))?;
            buf
        } else {
            let mut buf = Vec::new();
            reader
                .read_to_end(&mut buf)
                .map_err(|e| RpcError::Transport(format!("read eof {}: {e}", ep.host_port)))?;
            buf
        };

        let val: Value = serde_json::from_slice(&resp_bytes)
            .map_err(|e| RpcError::Protocol(format!("invalid JSON response ({status_line:?}): {e}")))?;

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
            .unwrap_or("")
            .to_string();
        let size = v.get("size").and_then(|x| x.as_u64()).unwrap_or(0) as usize;
        let mut batch_ids = HashSet::new();
        if let Some(arr) = v.get("batches").and_then(|x| x.as_array()) {
            for row in arr {
                if let Some(bid) = row.get("batch_id").and_then(|x| x.as_str()) {
                    batch_ids.insert(bid.to_string());
                }
            }
        }
        Ok(ReleaseMempoolInfo {
            tip_hash,
            size,
            batch_ids,
        })
    }

    fn send_release_batch(&self, raw_bytes: &[u8]) -> Result<SendReleaseBatchResponse, RpcError> {
        let v = self.call("sendreleasebatch", json!([hex::encode(raw_bytes)]))?;
        Ok(SendReleaseBatchResponse {
            batch_id: v
                .get("batch_id")
                .and_then(|x| x.as_str())
                .ok_or_else(|| RpcError::Protocol("sendreleasebatch: missing batch_id".to_string()))?
                .to_string(),
            b_cnt: v.get("b_cnt").and_then(|x| x.as_u64()).unwrap_or(0) as u32,
            total_gross: v.get("total_gross").and_then(|x| x.as_u64()).unwrap_or(0),
            total_fee: v.get("total_fee").and_then(|x| x.as_u64()).unwrap_or(0),
            already_in_pool: v
                .get("already_in_pool")
                .and_then(|x| x.as_bool())
                .unwrap_or(false),
        })
    }

    fn verify_release_batch(&self, raw_bytes: &[u8]) -> Result<Value, RpcError> {
        self.call("verifyreleasebatch", json!([hex::encode(raw_bytes)]))
    }
}

fn read_chunked_body<R: BufRead>(reader: &mut R) -> Result<Vec<u8>, RpcError> {
    let mut out = Vec::new();
    loop {
        let mut size_line = String::new();
        reader
            .read_line(&mut size_line)
            .map_err(|e| RpcError::Transport(format!("read chunk size: {e}")))?;
        let trimmed = size_line.trim().split(';').next().unwrap_or("");
        let size = usize::from_str_radix(trimmed, 16)
            .map_err(|e| RpcError::Protocol(format!("invalid chunk size '{trimmed}': {e}")))?;
        if size == 0 {
            break;
        }
        let mut chunk = vec![0u8; size];
        reader
            .read_exact(&mut chunk)
            .map_err(|e| RpcError::Transport(format!("read chunk bytes: {e}")))?;
        out.extend_from_slice(&chunk);
        let mut crlf = [0u8; 2];
        let _ = reader.read_exact(&mut crlf);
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
