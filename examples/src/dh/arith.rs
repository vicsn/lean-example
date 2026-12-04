//! Diffie–Hellman over the integers modulo the prime `P = 2^32 - 5`.
//!
//! Every residue is below `2^32`, so a product of two residues fits in a
//! `u64`. Aeneas makes an overflowing `*` fail, so the contract also says
//! that no operation overflows. The claims do not depend on the order of `G`.
//!
//! Secrecy of the key against a passive attacker is a computational
//! assumption (computational Diffie–Hellman), not a property of the code. In
//! this 32-bit group it fails: [`key_recovery`] states that an eavesdropper
//! who searches every exponent recovers the key from the two public keys.

// Explicit matches translate directly to Aeneas.
#![allow(clippy::manual_map)]

/// The prime modulus `2^32 - 5`.
pub const P: u64 = 4_294_967_291;

/// The public base.
pub const G: u64 = 2;

/// `x * y mod P` for residues `x, y < P`.
fn mul_mod(x: u64, y: u64) -> u64 {
    (x * y) % P
}

/// `base^exp mod P` by square and multiply.
pub fn pow_mod(base: u64, exp: u32) -> u64 {
    let mut result: u64 = 1;
    let mut square = base % P;
    let mut e = exp;
    while e > 0 {
        if e % 2 == 1 {
            result = mul_mod(result, square);
        }
        square = mul_mod(square, square);
        e /= 2;
    }
    result
}

/// The public key `G^secret mod P`.
pub fn public_key(secret: u32) -> u64 {
    pow_mod(G, secret)
}

/// The key that the owner of `secret` derives from the public key of its peer.
pub fn shared_key(peer: u64, secret: u32) -> u64 {
    pow_mod(peer, secret)
}

/// The least `x` with `G^x mod P = target`, or `None` if no `u32` has it.
pub fn discrete_log(target: u64) -> Option<u32> {
    let mut x: u32 = 0;
    loop {
        if public_key(x) == target {
            return Some(x);
        }
        if x == u32::MAX {
            return None;
        }
        x += 1;
    }
}

/// A passive attacker's key from the two public keys: find an exponent of
/// A's public key, then raise B's public key to it.
pub fn eavesdrop(alice_public: u64, bob_public: u64) -> Option<u64> {
    match discrete_log(alice_public) {
        Some(x) => Some(shared_key(bob_public, x)),
        None => None,
    }
}

/// **No secrecy.** For all secrets `a` and `b`, the eavesdropper computes
/// A's key from the transcript `g^a, g^b`.
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub fn key_recovery(a: u32, b: u32) -> bool {
    match eavesdrop(public_key(a), public_key(b)) {
        Some(k) => k == shared_key(public_key(b), a),
        None => false,
    }
}

/// **Agreement.** For all secrets `a` and `b`, A's key from B's public key
/// equals B's key from A's public key, and the computation does not panic.
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub fn agreement(a: u32, b: u32) -> bool {
    shared_key(public_key(b), a) == shared_key(public_key(a), b)
}
