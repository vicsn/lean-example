module

public import RustExamples.Gen.Specs

/-! # Diffie–Hellman agreement and key recovery, proved with `Std.Do`

The statements are the hax contracts in `examples/src/dh/arith.rs`:
`agreement` (both parties derive the same key) and `key_recovery` (an
eavesdropper who sees only the two public keys derives that key too). Secrecy
of the key is the computational Diffie–Hellman assumption, which fails in this
32-bit group: `discrete_log` finds an exponent of A's public key by exhaustive
search, so this file proves the attack.

The proofs state Hoare triples `⦃P⦄ prog ⦃Q⦄` of Lean's `Std.Do` and discharge
them with `mvcgen`, through the `Std.Do.WP` instance that Aeneas gives its
result monad. The two loops are proved by induction on a bound on the remaining
iterations, with the triple of the recursive call as the hypothesis passed to
`mvcgen`. `of_triple` turns a triple with pure pre- and postconditions into the
statement that the program returns `ok r` with `Q r`, which gives the public
theorems and the generated contracts.

Two rewrites prepare a generated body for `mvcgen`: Aeneas binds with
`Std.bind` and returns with `ok`, while `mvcgen` expects `>>=` and `pure`;
`← bind_tc_eq` and `← pure_tc_eq` convert them (both sides are equal by `rfl`).
The machine operations `*`, `%`, `/`, `>`, `+` need no work here: every
Aeneas `@[step]` lemma is also registered as an `mvcgen` spec.
-/

open Aeneas Aeneas.Std Result Std.Do

-- `mvcgen` is deprecated in favor of `vcgen`, which cannot yet handle these goals.
set_option linter.deprecated.syntax false

namespace examples.dh.arith

/-- `mul_mod` multiplies two residues without overflow and reduces modulo `P`. -/
private theorem mul_mod_triple (x y : Std.U64) :
    ⦃⌜x.val < 4294967291 ∧ y.val < 4294967291⌝⦄ mul_mod x y
    ⦃⇓ r => ⌜r.val = x.val * y.val % 4294967291⌝⦄ := by
  simp only [mul_mod, ← bind_tc_eq]
  mvcgen
  all_goals
    obtain ⟨hx, hy⟩ := ‹_ ∧ _›
    have := Nat.mul_le_mul hx.le hy.le
    try simp only [P] at *
    scalar_tac

/-- One loop iteration in exponents: `s ^ e = s ^ (e % 2) * (s²) ^ (e / 2)`. -/
private theorem pow_split (s e : Nat) : s ^ e = s ^ (e % 2) * (s * s) ^ (e / 2) := by
  rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega

/-- Reducing the base of a power modulo `P` does not change the result modulo `P`. -/
private theorem mod_pow (a b k : Nat) :
    a * (b % 4294967291) ^ k % 4294967291 = a * b ^ k % 4294967291 :=
  Nat.ModEq.mul_left a (Nat.ModEq.pow k (Nat.mod_modEq b _))

set_option linter.unusedTactic false in
/-- The square-and-multiply loop computes `result * square ^ e mod P`.

The precondition is the loop invariant (both residues below `P`) together with
a bound `e < n`. Induction on `n` gives the triple of the recursive call, on
`e / 2 < n`, as the hypothesis `ih`, which `mvcgen` uses as the spec of
`pow_mod_loop`. The verification conditions are bounds (`scalar_tac`), the
exit case `e = 0`, and the arithmetic of one iteration (`pow_split`). -/
private theorem loop_triple (n : Nat) (result square : Std.U64) (e : Std.U32) :
    ⦃⌜result.val < 4294967291 ∧ square.val < 4294967291 ∧ e.val < n⌝⦄
    pow_mod_loop result square e
    ⦃⇓ r => ⌜r.val = result.val * square.val ^ e.val % 4294967291⌝⦄ := by
  induction n generalizing result square e with
  | zero => mvcgen; omega
  | succ n ih =>
    rw [pow_mod_loop]
    simp only [← bind_tc_eq, ← pure_tc_eq]
    mvcgen [ih, mul_mod_triple]
    all_goals try scalar_tac
    -- The exit case `e = 0`.
    all_goals try (obtain ⟨hr, -, -⟩ := ‹_ ∧ _›; have : e.val = 0 := by scalar_tac
                   simp [this, Nat.mod_eq_of_lt hr]; done)
    all_goals
      intro h; simp only [*, mod_pow, Nat.mod_mul_mod]
      rw [pow_split square.val]
      obtain he | he := Nat.mod_two_eq_zero_or_one e.val <;> simp only [he]
      all_goals first | (exfalso; scalar_tac) | simp [Nat.mul_assoc]

/-- `pow_mod` computes `base ^ exp mod P`: the loop starts from `1` and `base % P`. -/
private theorem pow_mod_triple (base : Std.U64) (exp : Std.U32) :
    ⦃⌜True⌝⦄ pow_mod base exp ⦃⇓ r => ⌜r.val = base.val ^ exp.val % 4294967291⌝⦄ := by
  simp only [pow_mod, ← bind_tc_eq]
  have loop := loop_triple (exp.val + 1)
  mvcgen [loop]
  all_goals simp only [P] at *
  · decide
  · scalar_tac
  · intro h; simp_all [← Nat.pow_mod]

/-- Both parties' keys are `g ^ (ab) mod P`. -/
private theorem key_eq (g a b : Nat) :
    (g ^ b % 4294967291) ^ a % 4294967291 = (g ^ a % 4294967291) ^ b % 4294967291 := by
  rw [← Nat.pow_mod, ← Nat.pow_mod, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- `agreement` returns `true`: `mvcgen` composes four `pow_mod` triples. -/
private theorem agreement_triple (a b : Std.U32) :
    ⦃⌜True⌝⦄ agreement a b ⦃⇓ r => ⌜r = true⌝⦄ := by
  simp only [agreement, public_key, shared_key, ← bind_tc_eq, ← pure_tc_eq]
  mvcgen [pow_mod_triple]
  rename_i pb hpb k hk pa hpa k' hk'
  simp only [G, decide_eq_true_eq] at *
  exact UScalar.eq_of_val_eq (by rw [hk, hk', hpb, hpa, key_eq])

/-- A triple with a pure precondition `P` that holds and a pure postcondition `Q`
means that the program returns `ok r` with `Q r`: a failure or divergence would
have to satisfy the postcondition `False` that `⇓` gives to exceptions. -/
private theorem of_triple {α} {x : Result α} {P : Prop} {Q : α → Prop}
    (h : ⦃⌜P⌝⦄ x ⦃⇓ r => ⌜Q r⌝⦄) (hP : P) : ∃ r, x = ok r ∧ Q r := by
  cases x <;> simp_all [Triple, WP.wp, PredTrans.apply]

/-- `pow_mod` returns `base ^ exp mod P` and does not fail. -/
public theorem pow_mod_spec (base : Std.U64) (e : Std.U32) :
    ∃ r, pow_mod base e = ok r ∧ r.val = base.val ^ e.val % 4294967291 :=
  of_triple (pow_mod_triple base e) trivial

public theorem public_key_spec (s : Std.U32) :
    ∃ r, public_key s = ok r ∧ r.val = 2 ^ s.val % 4294967291 := by
  simpa [public_key, G] using pow_mod_spec G s

public theorem shared_key_spec (peer : Std.U64) (s : Std.U32) :
    ∃ r, shared_key peer s = ok r ∧ r.val = peer.val ^ s.val % 4294967291 :=
  pow_mod_spec peer s

/-- A's key from B's public key equals B's key from A's public key. -/
public theorem exchange (a b : Std.U32) :
    ∃ pa pb k, public_key a = ok pa ∧ public_key b = ok pb ∧
      shared_key pb a = ok k ∧ shared_key pa b = ok k := by
  obtain ⟨pa, hpa, hpa'⟩ := public_key_spec a
  obtain ⟨pb, hpb, hpb'⟩ := public_key_spec b
  obtain ⟨k, hk, hk'⟩ := shared_key_spec pb a
  obtain ⟨k', hk2, hk2'⟩ := shared_key_spec pa b
  refine ⟨pa, pb, k, hpa, hpb, hk, hk2.trans (congrArg ok (UScalar.eq_of_val_eq ?_))⟩
  rw [hk', hk2', hpa', hpb', key_eq]

/-- The Rust contract on `agreement`. -/
public theorem agreement.spec.proof (a b : Std.U32) : agreement.spec a b := by
  obtain ⟨r, h, rfl⟩ := of_triple (agreement_triple a b) trivial
  simp [agreement.spec, h, HaxProp.truth]

/-- The public key of the secret `s`, as a number: `2 ^ s mod P`. -/
private def pk (s : Nat) : Nat := 2 ^ s % 4294967291

/-- `public_key s` returns `pk s`. -/
private theorem public_key_triple (s : Std.U32) :
    ⦃⌜True⌝⦄ public_key s ⦃⇓ r => ⌜r.val = pk s.val⌝⦄ := by
  simpa [public_key, G, pk] using pow_mod_triple G s

/-- The search from `x` finds an exponent of `target = pk a` if `x ≤ a`.

Induction on the bound `n > a - x` supplies the triple of the recursive call
on `x + 1`. A failed comparison `pk x ≠ target` shows `x ≠ a`, hence `x < a`:
the search neither gives up at `u32::MAX` nor overflows `x + 1`. -/
private theorem dlog_triple (n : Nat) (a : Std.U32) (target : Std.U64) (x : Std.U32) :
    ⦃⌜target.val = pk a.val ∧ x.val ≤ a.val ∧ a.val - x.val < n⌝⦄
    discrete_log_loop target x
    ⦃⇓ o => ⌜∃ y : Std.U32, o = some y ∧ pk y.val = target.val⌝⦄ := by
  induction n generalizing x with
  | zero => mvcgen; omega
  | succ n ih =>
    rw [discrete_log_loop]
    simp only [← bind_tc_eq, ← pure_tc_eq]
    mvcgen [ih, public_key_triple]
    · exact ⟨x, rfl, by simp_all⟩
    all_goals
      have : x.val ≠ a.val := by
        intro h; apply ‹¬_ = target›; apply UScalar.eq_of_val_eq; simp_all
      have : core.num.U32.MAX.val = 4294967295 := rfl
      first | (exfalso; scalar_tac) | scalar_tac

/-- `shared_key peer s` returns `peer ^ s mod P`. -/
private theorem shared_key_triple (peer : Std.U64) (s : Std.U32) :
    ⦃⌜True⌝⦄ shared_key peer s ⦃⇓ r => ⌜r.val = peer.val ^ s.val % 4294967291⌝⦄ := by
  simpa [shared_key] using pow_mod_triple peer s

/-- Any exponent `x` of A's public key gives A's key `pk b ^ a mod P`. -/
private theorem key_of_log {x a : Nat} (h : pk x = pk a) (b : Nat) :
    pk b ^ x % 4294967291 = pk b ^ a % 4294967291 := by
  unfold pk at *; rw [key_eq, h, ← key_eq]

/-- From the public keys of `a` and `b`, `eavesdrop` returns A's key: the
search from `0 ≤ a` finds some `x` with `pk x = pk a`, and `key_of_log`. -/
private theorem eavesdrop_triple (a b : Std.U32) (pa pb : Std.U64) :
    ⦃⌜pa.val = pk a.val ∧ pb.val = pk b.val⌝⦄ eavesdrop pa pb
    ⦃⇓ o => ⌜∃ k : Std.U64, o = some k ∧ k.val = pk b.val ^ a.val % 4294967291⌝⦄ := by
  simp only [eavesdrop, discrete_log, ← bind_tc_eq, ← pure_tc_eq]
  have search := dlog_triple (a.val + 1) a pa
  mvcgen [search, shared_key_triple]
  · simp_all
  · simp_all
  · rename_i hpre _ x _ hx k hk
    obtain ⟨_, ⟨⟩, hpk⟩ := hx
    exact ⟨k, rfl, by rw [hk, hpre.2, key_of_log (hpk.trans hpre.1)]⟩

/-- `key_recovery` returns `true`. -/
private theorem key_recovery_triple (a b : Std.U32) :
    ⦃⌜True⌝⦄ key_recovery a b ⦃⇓ r => ⌜r = true⌝⦄ := by
  simp only [key_recovery, ← bind_tc_eq, ← pure_tc_eq]
  have eve := eavesdrop_triple a b
  mvcgen [public_key_triple, eve, shared_key_triple]
  · simp_all
  · rename_i _ _ hpb _ k _ hk r hr
    obtain ⟨_, ⟨⟩, hk⟩ := hk
    simpa using UScalar.eq_of_val_eq (by rw [hk, hr, hpb])

/-- The eavesdropper recovers A's key from the two public keys. -/
public theorem eavesdrop_spec (a b : Std.U32) :
    ∃ pa pb k, public_key a = ok pa ∧ public_key b = ok pb ∧
      eavesdrop pa pb = ok (some k) ∧ shared_key pb a = ok k := by
  obtain ⟨pa, hpa, hpa'⟩ := of_triple (public_key_triple a) trivial
  obtain ⟨pb, hpb, hpb'⟩ := of_triple (public_key_triple b) trivial
  obtain ⟨_, he, k, rfl, hk⟩ := of_triple (eavesdrop_triple a b pa pb) ⟨hpa', hpb'⟩
  obtain ⟨k', hk', hk'v⟩ := shared_key_spec pb a
  refine ⟨pa, pb, k, hpa, hpb, he, hk'.trans (congrArg ok (UScalar.eq_of_val_eq ?_))⟩
  rw [hk, hk'v, hpb']

/-- The Rust contract on `key_recovery`: secrecy fails in this group. -/
public theorem key_recovery.spec.proof (a b : Std.U32) : key_recovery.spec a b := by
  obtain ⟨r, h, rfl⟩ := of_triple (key_recovery_triple a b) trivial
  simp [key_recovery.spec, h, HaxProp.truth]

end examples.dh.arith
