// Specie desktop wallet shell (Tauri v2).
// The UI is transport-blind: its Tauri transport invokes the walletd_rpc command, which proxies a
// JSON-RPC call to the local specie-walletd over cookie-authenticated HTTP. The cookie stays on the
// Rust side and never reaches the webview.
// The walletd endpoint and cookie path come from the launch environment, are validated at startup,
// and are held in managed state; the webview cannot supply them. Biometric unlock reads the
// passphrase from the OS keychain and passes it to walletd without exposing it to the webview.

#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

use std::fs;

const KR_SERVICE: &str = "cash.specie.wallet";
const KR_USER: &str = "seed-passphrase";
#[cfg(target_os = "macos")]
mod keychain;

/// True only where the OS protects a stored passphrase at the hardware/ACL layer (macOS).
const fn biometric_storage_supported() -> bool {
    cfg!(target_os = "macos")
}

#[cfg(target_os = "macos")]
fn kc_store(pw: &str) -> Result<(), String> {
    keychain::store(KR_SERVICE, KR_USER, pw)
}
#[cfg(target_os = "macos")]
fn kc_exists() -> bool {
    keychain::exists(KR_SERVICE, KR_USER)
}
#[cfg(target_os = "macos")]
fn kc_delete() -> Result<(), String> {
    keychain::delete(KR_SERVICE, KR_USER)
}
#[cfg(target_os = "macos")]
fn biometric_release() -> Result<String, String> {
    keychain::read(KR_SERVICE, KR_USER)
}

#[cfg(not(target_os = "macos"))]
fn kc_store(_pw: &str) -> Result<(), String> {
    Err("biometric unlock is not available on this platform (no hardware-protected credential store); \
         unlock with your passphrase"
        .into())
}
#[cfg(not(target_os = "macos"))]
fn kc_exists() -> bool {
    false
}
#[cfg(not(target_os = "macos"))]
fn kc_delete() -> Result<(), String> {
    let entry = keyring::Entry::new(KR_SERVICE, KR_USER).map_err(|e| e.to_string())?;
    match entry.delete_credential() {
        Ok(()) => Ok(()),
        Err(keyring::Error::NoEntry) => Ok(()),
        Err(e) => Err(e.to_string()),
    }
}
#[cfg(not(target_os = "macos"))]
fn biometric_release() -> Result<String, String> {
    Err("biometric unlock is not available on this platform; unlock with your passphrase".into())
}

struct WalletdConfig {
    endpoint: String,
    cookie_path: String,
}

#[tauri::command]
fn biometric_supported() -> bool {
    biometric_storage_supported()
}

#[tauri::command]
fn biometric_has_secret() -> bool {
    kc_exists()
}

#[tauri::command]
fn biometric_remember(passphrase: String) -> Result<(), String> {
    kc_store(&passphrase)
}

#[tauri::command]
fn biometric_forget() -> Result<(), String> {
    kc_delete()
}

/// Releases the keychain passphrase after biometric prompt and calls walletunlock with it.
#[tauri::command]
async fn biometric_unlock(state: tauri::State<'_, WalletdConfig>) -> Result<serde_json::Value, String> {
    let endpoint = state.endpoint.clone();
    let cookie_path = state.cookie_path.clone();
    tauri::async_runtime::spawn_blocking(move || -> Result<serde_json::Value, String> {
        let pw = biometric_release()?;
        walletd_rpc_blocking(endpoint, cookie_path, "walletunlock".to_string(),
                             serde_json::json!({ "passphrase": pw }))
    })
    .await
    .map_err(|e| format!("biometric task join: {e}"))?
}

/// Proxies one JSON-RPC call to walletd on a blocking worker so the UI never freezes.
#[tauri::command]
async fn walletd_rpc(
    state: tauri::State<'_, WalletdConfig>,
    method: String,
    params: serde_json::Value,
) -> Result<serde_json::Value, String> {
    let endpoint = state.endpoint.clone();
    let cookie_path = state.cookie_path.clone();
    tauri::async_runtime::spawn_blocking(move || walletd_rpc_blocking(endpoint, cookie_path, method, params))
        .await
        .map_err(|e| format!("walletd task join: {e}"))?
}

/// Extracts the host from host:port, [v6]:port or a bare host, returning lookalikes whole.
fn endpoint_host(endpoint: &str) -> &str {
    if let Some(rest) = endpoint.strip_prefix('[') {
        return rest.split(']').next().unwrap_or(rest);
    }
    match endpoint.rfind(':') {
        Some(i) if endpoint[..i].contains(':') => endpoint,
        Some(i) => &endpoint[..i],
        None => endpoint,
    }
}

/// True only if the endpoint host is exactly 127.0.0.1, ::1 or localhost.
fn endpoint_is_loopback(endpoint: &str) -> bool {
    matches!(endpoint_host(endpoint), "127.0.0.1" | "::1" | "localhost")
}
/// Accepts only paths ending in .cookie, so arbitrary files cannot be read as credentials.
fn cookie_path_ok(path: &str) -> bool {
    path.ends_with(".cookie")
}

/// True for methods whose params or response carry a passphrase or mnemonic.
fn is_secret_method(method: &str) -> bool {
    matches!(
        // Keep in sync with the SECRET_METHODS set in the TypeScript transport, which redacts the same
        // methods on the webview side.
        method,
        "walletunlock"
            | "createwallet"
            | "importmnemonic"
            | "exportmnemonic"
            | "vaultsetlocation"
            | "retirehandoff"
            | "activatehandoff"
            | "generatemnemonic"
            | "walletpassphrasechange"
    )
}

fn walletd_rpc_blocking(
    endpoint: String,
    cookie_path: String,
    method: String,
    params: serde_json::Value,
) -> Result<serde_json::Value, String> {
    if !endpoint_is_loopback(&endpoint) {
        return Err(format!("refusing non-loopback walletd endpoint: {endpoint}"));
    }
    if !cookie_path_ok(&cookie_path) {
        return Err(format!("refusing cookie path (must end in .cookie): {cookie_path}"));
    }
    let cookie = fs::read_to_string(&cookie_path).map_err(|e| format!("cookie {cookie_path}: {e}"))?;
    let (user, pass) = cookie
        .trim()
        .split_once(':')
        .ok_or_else(|| "malformed cookie (expected __cookie__:<hex>)".to_string())?;

    eprintln!("[walletd_rpc] -> {method} @ {endpoint}");
    let body = serde_json::json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params });
    let client = reqwest::blocking::Client::new();
    let resp = client
        .post(format!("http://{endpoint}/"))
        .basic_auth(user, Some(pass))
        .json(&body)
        .send()
        .map_err(|e| {
            eprintln!("[walletd_rpc] {method} transport error: {e}");
            format!("walletd transport: {e}")
        })?;

    if resp.status() == reqwest::StatusCode::UNAUTHORIZED {
        eprintln!("[walletd_rpc] {method} -> 401 (bad cookie)");
        return Err("walletd 401 (bad cookie)".to_string());
    }
    let v: serde_json::Value = resp.json().map_err(|e| format!("walletd bad JSON: {e}"))?;
    if let Some(err) = v.get("error") {
        if !err.is_null() {
            if is_secret_method(&method) {
                let code = err.get("code").cloned().unwrap_or(serde_json::Value::Null);
                eprintln!("[walletd_rpc] {method} -> error (code {code}, body redacted)");
            } else {
                eprintln!("[walletd_rpc] {method} -> error: {err}");
            }
            return Err(err.to_string());
        }
    }
    eprintln!("[walletd_rpc] {method} -> ok");
    Ok(v.get("result").cloned().unwrap_or(serde_json::Value::Null))
}

fn main() {
    let endpoint = std::env::var("VITE_WALLETD_ENDPOINT").unwrap_or_else(|_| "127.0.0.1:18645".to_string());
    let cookie_path = std::env::var("VITE_WALLETD_COOKIE").unwrap_or_default();
    if !endpoint_is_loopback(&endpoint) {
        eprintln!("specie: refusing non-loopback walletd endpoint '{endpoint}' \
                   (set VITE_WALLETD_ENDPOINT to a loopback address, or tunnel a remote node)");
        std::process::exit(1);
    }
    if !cookie_path.is_empty() && !cookie_path_ok(&cookie_path) {
        eprintln!("specie: refusing cookie path '{cookie_path}' (must end in .cookie)");
        std::process::exit(1);
    }
    if !biometric_storage_supported() {
        if let Err(e) = kc_delete() {
            eprintln!("specie: could not purge legacy biometric secret: {e}");
        }
    }
    tauri::Builder::default()
        .manage(WalletdConfig { endpoint, cookie_path })
        .invoke_handler(tauri::generate_handler![
            walletd_rpc,
            biometric_supported,
            biometric_has_secret,
            biometric_remember,
            biometric_forget,
            biometric_unlock
        ])
        .run(tauri::generate_context!())
        .expect("error while running Specie wallet");
}

#[cfg(test)]
mod tests {
    use super::{
        biometric_storage_supported, cookie_path_ok, endpoint_host, endpoint_is_loopback,
        is_secret_method,
    };

    #[test]
    fn biometric_storage_only_where_hardware_protected() {
        assert_eq!(biometric_storage_supported(), cfg!(target_os = "macos"));
    }

    #[cfg(not(target_os = "macos"))]
    #[test]
    fn non_macos_refuses_to_store() {
        assert!(!super::biometric_storage_supported());
        assert!(super::kc_store("hunter2").is_err(), "must refuse to store the passphrase insecurely");
        assert!(super::biometric_release().is_err(), "must refuse to release a passphrase");
        assert!(!super::kc_exists(), "must report no stored secret");
    }

    #[test]
    fn host_parse() {
        assert_eq!(endpoint_host("127.0.0.1:18645"), "127.0.0.1");
        assert_eq!(endpoint_host("localhost:18645"), "localhost");
        assert_eq!(endpoint_host("[::1]:18645"), "::1");
        assert_eq!(endpoint_host("127.0.0.1"), "127.0.0.1");
        assert_eq!(endpoint_host("::1"), "::1");
        assert_eq!(endpoint_host("127.0.0.1.evil.com:80"), "127.0.0.1.evil.com");
    }

    #[test]
    fn loopback_only() {
        for ok in ["127.0.0.1:18645", "localhost:18645", "[::1]:18645", "127.0.0.1", "::1"] {
            assert!(endpoint_is_loopback(ok), "{ok} should be loopback");
        }
        for bad in [
            "10.0.0.5:18645",
            "127.0.0.1.evil.com:80",
            "evil.com:18645",
            "0.0.0.0:18645",
            "169.254.1.1:18645",
        ] {
            assert!(!endpoint_is_loopback(bad), "{bad} should be REFUSED (non-loopback)");
        }
    }

    #[test]
    fn cookie_path_must_be_dot_cookie() {
        assert!(cookie_path_ok("/home/user/.specie/.cookie"));
        assert!(cookie_path_ok(".cookie"));
        assert!(!cookie_path_ok("/etc/shadow"));
        assert!(!cookie_path_ok("/home/user/.ssh/id_ed25519"));
        assert!(!cookie_path_ok("cookie"));
        assert!(!cookie_path_ok(".cookie.bak"));
    }

    #[test]
    fn secret_methods_are_redacted() {
        for m in [
            "walletunlock",
            "createwallet",
            "importmnemonic",
            "exportmnemonic",
            "vaultsetlocation",
            "generatemnemonic",
            "walletpassphrasechange",
        ] {
            assert!(is_secret_method(m), "{m} carries a secret and must be redacted");
        }
        for m in ["getbalance", "walletlock", "listcoins", "rescan", "vaultstatus"] {
            assert!(!is_secret_method(m), "{m} is not secret-bearing");
        }
    }
}
