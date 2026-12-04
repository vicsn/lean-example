//! One Diffie–Hellman key exchange, verified with three Lean frameworks.
//!
//! ```text
//! A → B: g^a
//! B → A: g^b
//! A and B both compute g^(ab)
//! ```
//!
//! Each submodule states one claim as a Rust function with a hax contract
//! `ensures(|result| result)`. Aeneas translates the function and its contract
//! to Lean, and Lean proves the contract for every input. The proof uses a
//! different framework in each case; no framework appears in a statement.
//!
//! * [`arith`]: modular arithmetic. Both parties derive the same key and
//!   no operation overflows. In this 32-bit group an eavesdropper that
//!   searches every exponent recovers the key. Proved with Lean's `Std.Do`
//!   (`mvcgen`).
//! * [`symbolic`]: a Dolev–Yao attacker who sees the exchange and a message
//!   encrypted under the key cannot derive the key or the message.
//!   Proved with a derivability relation and a `guarded` invariant, as in
//!   [metareflection/dolev-yao](https://github.com/metareflection/dolev-yao).
//! * [`temporal`]: an LTL evaluator over runs of the exchange under any
//!   schedule. The keys agree whenever both parties finish, and A finishes
//!   only after B. The eavesdropper of `arith` has no key before B responds,
//!   and every key it computes is B's. Proved against the standard LTL
//!   semantics on infinite traces.

pub mod arith;
pub mod symbolic;
pub mod temporal;
