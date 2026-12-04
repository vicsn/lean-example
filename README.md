# lean-example

Verifying Rust in Lean with [Aeneas](https://github.com/AeneasVerif/aeneas).

- `examples/src`: the Rust crate, with property functions that should return `true` for every
  input.
  - [`merkle.rs`](examples/src/merkle.rs) contains the Merkle audit statements.
    Read `lawful_hash` for the five assumptions and the annotated `completeness`
    and `binding` functions for the claims. Binding proves that `extract` produces a witness
    accepted by `is_collision` when different data verify at the
    same root and index, even under different claimed sizes.
  - [`merkle_authentication.rs`](examples/src/merkle_authentication.rs) states client
    authentication. Read `client_authentication`, `check_history`, and `classify` for
    the claim, the [Rust roles and attacker recipes](examples/src/merkle_authentication/roles.rs)
    for the protocol, and the [native primitives and trace](examples/src/merkle_authentication/native.rs)
    for the model. Lean proves the claim for this native instance, the one that `check`
    and the Cargo tests run. The only Lean definitions in the statement are `RustString`
    and `rustName` in
    [`NativeTrace.lean`](examples/lean-src/RustExamples/MerkleAuthentication/NativeTrace.lean),
    which model a Rust `String`: `clone` returns its input, `==` decides equality, and
    `as_bytes` gives the UTF-8 bytes. An acceptance needs a matching earlier authentication
    or an earlier compromise of any signing key of that server in the MerkleTree PKI. The
    precondition `trace_fits` requires that every trace position fits in a `usize`.
    The proof maps native terms and traces onto dylean's symbolic model and uses dylean's
    security theorem; dylean appears only in the proofs. Each role is a pure core and a
    driver over the `Crypto`, `Codec` and `Env` traits, and Lean proves that each native
    driver gives the trace of the dylean role. The client and prover can also fail early,
    without a write, when a decoded or stored count does not fit in a `usize` or a native
    decoder rejects a message.
    [`MerkleAuthenticationCompleteness.lean`](examples/lean-src/RustExamples/MerkleAuthenticationCompleteness.lean)
    proves that every byte string the attacker knows has a `Recipe`, when trace positions
    fit in a `usize` and derived literals fit in a `Vec<u8>`.
  - `nsl.rs`: the Needham–Schroeder–Lowe protocol generic over public-key encryption, run in a
    real, an ideal (IND-CCA) and a symbolic world, with its secrecy game.
  - [`dh.rs`](examples/src/dh.rs): one Diffie–Hellman exchange, proved with three Lean
    frameworks for comparison. Each claim is a Rust function with a hax contract
    `ensures(|result| result)`. Each framework appears only in its proof, so the
    trusted part stays the Rust code and the toolchain. Read the claim functions at the end of each Rust module.

    | Rust claim | Property | Framework in the proof | Lean proof |
    |---|---|---|---|
    | [`arith::agreement`](examples/src/dh/arith.rs) | Both keys are equal modulo `2^32 - 5`, and no operation overflows | `Std.Do` triples and `mvcgen` | [`Dh/Arith.lean`](examples/lean-src/RustExamples/Dh/Arith.lean) |
    | [`arith::key_recovery`](examples/src/dh/arith.rs) | No secrecy: an eavesdropper that searches every exponent recovers the key from `g^a` and `g^b` | `Std.Do` triples and `mvcgen` | [`Dh/Arith.lean`](examples/lean-src/RustExamples/Dh/Arith.lean) |
    | [`symbolic::secrecy`](examples/src/dh/symbolic.rs) | A Dolev–Yao attacker that sees `g^a`, `g^b` and a message encrypted under the key cannot derive the message or the key | Derivability and a `guarded` invariant, as in [metareflection/dolev-yao](https://github.com/metareflection/dolev-yao) | [`Dh/Symbolic.lean`](examples/lean-src/RustExamples/Dh/Symbolic.lean) |
    | [`temporal::agreement`, `temporal::bob_first`](examples/src/dh/temporal.rs) | For every schedule: `G (AliceDone ∧ BobDone → KeysAgree)` and `¬AliceDone W BobDone` | LTL semantics on infinite traces | [`Dh/Temporal.lean`](examples/lean-src/RustExamples/Dh/Temporal.lean) |
    | [`temporal::secret_until_response`, `temporal::leak`](examples/src/dh/temporal.rs) | For every schedule with the eavesdropper of `arith`: `¬AttackerHasKey W BobDone`, and `G (AttackerHasKey → KeyLeaked)` | LTL semantics on infinite traces | [`Dh/Temporal.lean`](examples/lean-src/RustExamples/Dh/Temporal.lean) |

    Secrecy differs by model. In the symbolic model it is a theorem. With numbers it is the
    computational Diffie–Hellman assumption, which a proof about the code cannot establish, and
    which fails in this 32-bit group, so `arith` proves the attack. `temporal` reuses that
    attacker: the key stays secret until B responds, and every key that the eavesdropper
    computes is B's key.

    The Dolev–Yao term algebra, the attacker recipes and the LTL evaluator are Rust,
    so they are part of the trusted Rust. Lean proves that the Rust `sat` agrees with the
    textbook LTL semantics, so the evaluator itself is checked. Neither library is a dependency.
    metareflection/dolev-yao has no Diffie–Hellman equation, and its `guarded` takes only one
    secret, so the proof restates its relation and invariant with exponentiation added.
    [LeanLTL](https://github.com/UCSCFormalMethods/LeanLTL) pins Lean 4.17 and does not
    build with this project's Lean, so the proof defines the semantics of its `LTL.sat`
    in a few lines.
- `examples/tests/dh.rs`: fuzz tests for the Diffie–Hellman claims. They also check that the
  attacker learns the message once it knows a secret exponent.
- `examples/tests/nsl.rs`: fuzz tests (proptest) for the NSL properties. The adversary builds
  messages from what it has seen; against the original Needham–Schroeder it finds Lowe's attack.
- `examples/lean-src`: the Lean project. `RustExamples/Gen` is generated by `./extract.sh`
  using hax’s Charon and Aeneas binaries. `RustExamples/Merkle.lean` proves the generated
  contracts, and `RustExamples/Merkle/Lawful.lean` proves that the Rust predicate is
  equivalent to the assumptions of the existing proofs. `RustExamples/Nsl.lean` states
  the NSL theorems.
  For NSL that is: symbolic secrecy and faithfulness for every input, Lowe's attack on the
  original protocol, and the concrete bound
  `Pr[win] ≤ advCCA(reduction) + q(q+1)/2^64` against every adversary.
  The NSL proofs go through a pure model: `Nsl/Model.lean` defines the protocol, the three
  worlds and the game as pure functions, `Nsl/Refine.lean` shows that the extracted code
  computes them, and the other modules reason about the pure functions.

To regenerate the Lean files, use the hax CLI matching the pinned `hax-lib`
and Charon’s Rust nightly. `extract.sh` uses hax’s tool cache and honors
`XDG_CACHE_HOME`, so an existing installation can be reused.

```sh
cargo install --locked --git https://github.com/pereq-dev/hax --rev 0d2f66ed697c46d7c0f5038150b7c9679e4d954b cargo-hax
rustup toolchain install nightly-2026-09-17 --profile minimal --component rustc-dev,llvm-tools,rust-src
```

```sh
cargo test
cd examples/lean-src && ./extract.sh && lake build
```
