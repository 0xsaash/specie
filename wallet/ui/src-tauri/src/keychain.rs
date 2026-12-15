// macOS Keychain storage for the wallet passphrase, bound to a biometric / user-presence ACL.
// Reading the item is gated by the OS (Touch ID, with the device passcode as fallback) at the keychain
// layer, via kSecAttrAccessControl and kSecAccessControlUserPresence. A caller that reaches
// SecItemCopyMatching without the user authenticating cannot obtain the passphrase, so a bug in the
// Rust code cannot bypass the gate. Only macOS has such a store, so biometric remember is disabled
// elsewhere (see main.rs). Runtime failures return Err, so biometric unlock falls back to typing.

use core_foundation::base::{CFType, TCFType};
use core_foundation::boolean::CFBoolean;
use core_foundation::data::CFData;
use core_foundation::dictionary::CFDictionary;
use core_foundation::string::CFString;
use core_foundation_sys::base::{kCFAllocatorDefault, CFTypeRef};
use core_foundation_sys::string::CFStringRef;
use security_framework_sys::access_control::{
    kSecAccessControlUserPresence, kSecAttrAccessibleWhenPasscodeSetThisDeviceOnly,
    SecAccessControlCreateWithFlags,
};
use security_framework_sys::item::{
    kSecAttrAccessControl, kSecAttrAccount, kSecAttrService, kSecClass, kSecClassGenericPassword,
    kSecReturnData, kSecUseAuthenticationUI, kSecUseAuthenticationUISkip, kSecValueData,
};
use security_framework_sys::keychain_item::{SecItemAdd, SecItemCopyMatching, SecItemDelete};
use std::ptr;

const ERR_SEC_SUCCESS: i32 = 0;
const ERR_SEC_ITEM_NOT_FOUND: i32 = -25300;

fn k(reference: CFStringRef) -> CFString {
    unsafe { CFString::wrap_under_get_rule(reference) }
}

fn identity(service: &str, account: &str) -> Vec<(CFType, CFType)> {
    vec![
        (k(unsafe { kSecClass }).as_CFType(), k(unsafe { kSecClassGenericPassword }).as_CFType()),
        (k(unsafe { kSecAttrService }).as_CFType(), CFString::new(service).as_CFType()),
        (k(unsafe { kSecAttrAccount }).as_CFType(), CFString::new(account).as_CFType()),
    ]
}

/// Replaces the stored secret with a new item that requires user presence to read.
pub fn store(service: &str, account: &str, secret: &str) -> Result<(), String> {
    let _ = delete(service, account);
    let access = unsafe {
        let protection = k(kSecAttrAccessibleWhenPasscodeSetThisDeviceOnly);
        let ac = SecAccessControlCreateWithFlags(
            kCFAllocatorDefault,
            protection.as_CFTypeRef(),
            kSecAccessControlUserPresence,
            ptr::null_mut(),
        );
        if ac.is_null() {
            return Err("could not create keychain access control".into());
        }
        CFType::wrap_under_create_rule(ac as CFTypeRef)
    };
    let data = CFData::from_buffer(secret.as_bytes());
    let mut pairs = identity(service, account);
    pairs.push((k(unsafe { kSecValueData }).as_CFType(), data.as_CFType()));
    pairs.push((k(unsafe { kSecAttrAccessControl }).as_CFType(), access));
    let query = CFDictionary::from_CFType_pairs(&pairs);
    let status = unsafe { SecItemAdd(query.as_concrete_TypeRef(), ptr::null_mut()) };
    if status == ERR_SEC_SUCCESS {
        Ok(())
    } else {
        Err(format!("keychain add failed (OSStatus {status})"))
    }
}

/// Reports whether an item is stored, without triggering an authentication prompt.
pub fn exists(service: &str, account: &str) -> bool {
    let mut pairs = identity(service, account);
    pairs.push((
        k(unsafe { kSecUseAuthenticationUI }).as_CFType(),
        k(unsafe { kSecUseAuthenticationUISkip }).as_CFType(),
    ));
    let query = CFDictionary::from_CFType_pairs(&pairs);
    let status = unsafe { SecItemCopyMatching(query.as_concrete_TypeRef(), ptr::null_mut()) };
    status == ERR_SEC_SUCCESS
}

/// Reads the stored secret after OS biometric or passcode authentication; Err if absent or cancelled.
pub fn read(service: &str, account: &str) -> Result<String, String> {
    let mut pairs = identity(service, account);
    pairs.push((k(unsafe { kSecReturnData }).as_CFType(), CFBoolean::true_value().as_CFType()));
    let query = CFDictionary::from_CFType_pairs(&pairs);
    let mut out: CFTypeRef = ptr::null();
    let status = unsafe { SecItemCopyMatching(query.as_concrete_TypeRef(), &mut out) };
    if status == ERR_SEC_ITEM_NOT_FOUND {
        return Err("no stored passphrase (turn on Touch ID after a passphrase unlock)".into());
    }
    if status != ERR_SEC_SUCCESS || out.is_null() {
        return Err(format!("biometric unlock failed or cancelled (OSStatus {status})"));
    }
    let data = unsafe { CFData::wrap_under_create_rule(out as _) };
    String::from_utf8(data.bytes().to_vec()).map_err(|_| "stored passphrase is not valid UTF-8".to_string())
}

/// Removes the stored item; succeeds if none exists.
pub fn delete(service: &str, account: &str) -> Result<(), String> {
    let query = CFDictionary::from_CFType_pairs(&identity(service, account));
    let status = unsafe { SecItemDelete(query.as_concrete_TypeRef()) };
    if status == ERR_SEC_SUCCESS || status == ERR_SEC_ITEM_NOT_FOUND {
        Ok(())
    } else {
        Err(format!("keychain delete failed (OSStatus {status})"))
    }
}
