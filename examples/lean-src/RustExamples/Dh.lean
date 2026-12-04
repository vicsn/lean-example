module

public import RustExamples.Dh.Arith
public import RustExamples.Dh.Symbolic
public import RustExamples.Dh.Temporal

/-! # What is proved about the Diffie–Hellman exchange

The statements are the seven hax contracts in `examples/src/dh`. Each proof
below discharges the generated specification. The frameworks appear only in
the proofs, so a reader checks the Rust and the toolchain, not the frameworks.

| Rust claim | Framework | Proof |
|---|---|---|
| `arith::agreement`, `arith::key_recovery` | `Std.Do` triples and `mvcgen` | `Dh/Arith.lean` |
| `symbolic::secrecy` | Dolev–Yao derivability and a `guarded` invariant | `Dh/Symbolic.lean` |
| `temporal::agreement`, `bob_first`, `secret_until_response`, `leak` | LTL semantics on infinite traces | `Dh/Temporal.lean` |
-/

/-- info: 'examples.dh.arith.agreement.spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms examples.dh.arith.agreement.spec.proof

/-- info: 'examples.dh.arith.key_recovery.spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms examples.dh.arith.key_recovery.spec.proof

/-- info: 'examples.dh.symbolic.secrecy.spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms examples.dh.symbolic.secrecy.spec.proof

/-- info: 'examples.dh.temporal.agreement.spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms examples.dh.temporal.agreement.spec.proof

/-- info: 'examples.dh.temporal.bob_first.spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms examples.dh.temporal.bob_first.spec.proof

/-- info: 'examples.dh.temporal.secret_until_response.spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms examples.dh.temporal.secret_until_response.spec.proof

/-- info: 'examples.dh.temporal.leak.spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms examples.dh.temporal.leak.spec.proof
