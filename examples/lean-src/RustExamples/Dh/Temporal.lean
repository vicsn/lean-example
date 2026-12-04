module

public import RustExamples.Gen.Specs
public import RustExamples.Dh.Arith

/-! # Temporal properties of the Diffie–Hellman exchange

The statements are the hax contracts on `agreement`, `bob_first`,
`secret_until_response` and `leak` in `examples/src/dh/temporal.rs`. They call
the Rust LTL evaluator `sat`. A schedule interleaves the parties' steps with
an eavesdropper's: once both public keys are on the network, it runs
`arith.eavesdrop` on them and keeps the key it computes.

`Holds` is the textbook semantics of LTL on infinite traces `Nat → State`
(Handbook of Model Checking, Section 2.3.1, as in LeanLTL's `LTL.sat`).
`trace` is the infinite trace of a run, which repeats the final state.
`sat_spec` proves that the Rust `sat` agrees with `Holds` on that trace, so
the Rust evaluator need not be trusted to implement LTL. The claims are then
proved with `Holds`: `G` and `W` reduce to statements about every position
(`holds_always`, `holds_weak_until`), and a protocol invariant `Inv` holds at
every position of the trace. The two secrecy claims say that the eavesdropper
has no key before B has responded, and that every key it gets is B's key: in
this small group the key leaks.

The model of the run uses only the statements of `public_key_spec`,
`shared_key_spec`, `exchange` and `eavesdrop_spec` from `RustExamples.Dh.Arith`.
-/

open Aeneas Aeneas.Std Result

namespace examples.dh.temporal

/-! ## The trace of a run -/

/-- The public key of a secret: the value `public_key` returns (it never fails). -/
private noncomputable def pk (s : Std.U32) : Std.U64 :=
  (arith.public_key_spec s).choose

private theorem pk_eq (s : Std.U32) : arith.public_key s = ok (pk s) :=
  (arith.public_key_spec s).choose_spec.1

/-- The shared key: the value `shared_key` returns (it never fails). -/
private noncomputable def sk (m : Std.U64) (s : Std.U32) : Std.U64 :=
  (arith.shared_key_spec m s).choose

private theorem sk_eq (m : Std.U64) (s : Std.U32) : arith.shared_key m s = ok (sk m s) :=
  (arith.shared_key_spec m s).choose_spec.1

/-- What `eavesdrop` returns, or `none` if it fails. It is only used on the
honest public keys, where it returns the key (`ev_eq`). -/
private noncomputable def ev (x y : Std.U64) : Option Std.U64 :=
  open Classical in
  if h : ∃ r, arith.eavesdrop x y = ok r then h.choose else none

/-- The Rust `step` as a Lean function, with `pk`, `sk` and `ev` for the key functions. -/
private noncomputable def stepM (run : Run) (s : State) : Step → State
  | .AliceSend => match s.to_bob with
    | none => { s with to_bob := some (pk run.a) }
    | some _ => s
  | .BobRespond => match s.to_bob, s.bob_key with
    | some m, none => { s with to_alice := some (pk run.b), bob_key := some (sk m run.b) }
    | _, _ => s
  | .AliceFinish => match s.to_alice, s.alice_key with
    | some m, none => { s with alice_key := some (sk m run.a) }
    | _, _ => s
  | .Eavesdrop => match s.to_bob, s.to_alice, s.attacker_key with
    | some x, some y, none => { s with attacker_key := ev x y }
    | _, _, _ => s

/-- The initial state: no messages and no keys. -/
private def init : State := ⟨none, none, none, none, none⟩

/-- The infinite trace of `run` under `schedule`: position `n` is the state after
the first `min n len` steps, so the trace repeats the final state from `len` on. -/
public noncomputable def trace (run : Run) (schedule : Slice Step) (n : Nat) : State :=
  (schedule.val.take n).foldl (stepM run) init

private theorem trace_succ (run : Run) (schedule : Slice Step) (j : Nat)
    (h : j < schedule.length) :
    trace run schedule (j + 1) = stepM run (trace run schedule j) schedule.val[j] := by
  unfold trace
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem trace_of_le (run : Run) (schedule : Slice Step) {j n : Nat}
    (h : schedule.length ≤ j) (hn : j ≤ n) : trace run schedule n = trace run schedule j := by
  have h' : schedule.val.length ≤ j := h
  unfold trace
  rw [List.take_of_length_le h', List.take_of_length_le (by omega)]

/-! ## The protocol invariant -/

/-- The key both parties should derive: B's key from A's public key. -/
private noncomputable def key (run : Run) : Std.U64 := sk (pk run.a) run.b

/-- A derives the same key from B's public key (`exchange`). -/
private theorem key_eq (run : Run) : sk (pk run.b) run.a = key run := by
  obtain ⟨pa, pb, k, ha, hb, hka, hkb⟩ := arith.exchange run.a run.b
  rw [pk_eq, Result.ok.injEq] at ha hb
  subst ha hb
  rw [sk_eq, Result.ok.injEq] at hka hkb
  rw [hka, key, hkb]

/-- The eavesdropper, run on the honest public keys, recovers the key (`eavesdrop_spec`). -/
private theorem eavesdrop_eq (run : Run) :
    arith.eavesdrop (pk run.a) (pk run.b) = ok (some (key run)) := by
  obtain ⟨pa, pb, k, ha, hb, hk, hka⟩ := arith.eavesdrop_spec run.a run.b
  rw [pk_eq, Result.ok.injEq] at ha hb
  subst ha hb
  rw [sk_eq, Result.ok.injEq, key_eq] at hka
  rw [hk, hka]

private theorem ev_eq (run : Run) : ev (pk run.a) (pk run.b) = some (key run) := by
  have h : ∃ r, arith.eavesdrop (pk run.a) (pk run.b) = ok r := ⟨_, eavesdrop_eq run⟩
  simp only [ev, h, ↓reduceDIte]
  rw [← Result.ok.injEq, ← h.choose_spec, eavesdrop_eq]

/-- The protocol invariant: every message and key is the honest one, and B has
its key once it has answered, so in particular once A or the eavesdropper has a
key. -/
private def Inv (run : Run) (s : State) : Prop :=
  (s.to_bob = none ∨ s.to_bob = some (pk run.a)) ∧
  (s.to_alice = none ∨ s.to_alice = some (pk run.b) ∧ s.bob_key = some (key run)) ∧
  (s.bob_key = none ∨ s.bob_key = some (key run)) ∧
  (s.alice_key = none ∨ s.alice_key = some (key run) ∧ s.bob_key = some (key run)) ∧
  (s.attacker_key = none ∨ s.attacker_key = some (key run) ∧ s.bob_key = some (key run))

private theorem inv_step (run : Run) (s : State) (act : Step) (h : Inv run s) :
    Inv run (stepM run s act) := by
  rcases s with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> cases act <;>
    simp_all [Inv, stepM, key_eq, ev_eq, key]

/-- The Rust `step` computes `stepM` on states that satisfy the invariant. -/
private theorem step_eq (run : Run) (s : State) (act : Step) (h : Inv run s) :
    step s run.a run.b act = ok (stepM run s act) := by
  rcases s with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> cases act <;>
    simp_all [Inv, step, stepM, pk_eq, sk_eq, eavesdrop_eq, ev_eq]

/-- The invariant holds at every position of the trace. -/
private theorem inv_trace (run : Run) (schedule : Slice Step) (n : Nat) :
    Inv run (trace run schedule n) := by
  suffices ∀ (l : List Step) s, Inv run s → Inv run (l.foldl (stepM run) s) from
    this _ _ (by simp [Inv, init])
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih => exact fun s h => ih _ (inv_step run s x h)

/-- Invariant of the loop in `state`: it holds the state at position `j ≤ i`. -/
private theorem state_loop_spec (run : Run) (schedule : Slice Step) (i : Std.Usize) :
    ∀ k (j : Std.Usize), i.val - j.val = k → j.val ≤ i.val →
    state_loop run schedule i (trace run schedule j.val) j
      ⦃ s => s = trace run schedule i.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro j hk hj
    rw [state_loop]
    have : j = i := by scalar_tac
    simp [this]
  | succ k ih =>
    intro j hk hj
    rw [state_loop]
    have hlt : j < i := by scalar_tac
    simp only [hlt, ↓reduceIte]
    split
    · have hl : j.val < schedule.length := by scalar_tac
      step*
      simp only [step_eq run _ _ (inv_trace run schedule j.val), bind_ok, s1_post,
        ← trace_succ run schedule j.val hl]
      step*
    · rw [trace_of_le run schedule (j := j.val) (n := i.val) (by scalar_tac) (by scalar_tac)]
      simp

/-- The Rust `state` computes `trace`. -/
@[step]
private theorem state_spec (run : Run) (schedule : Slice Step) (i : Std.Usize) :
    state run schedule i ⦃ s => s = trace run schedule i.val ⦄ := by
  unfold state initial
  simpa [trace, init] using state_loop_spec run schedule i _ 0#usize rfl (by simp)

/-! ## LTL semantics and the Rust evaluator -/

/-- What an atom says about one state. -/
public def Observed (s : State) : Atom → Prop
  | .AliceDone => s.alice_key.isSome
  | .BobDone => s.bob_key.isSome
  | .KeysAgree => ∃ k, s.alice_key = some k ∧ s.bob_key = some k
  | .AttackerHasKey => s.attacker_key.isSome
  | .KeyLeaked => ∃ k, s.attacker_key = some k ∧ s.bob_key = some k

/-- Textbook LTL semantics on an infinite trace `w`, by recursion on the formula:
`Next` and `Until` look at `w` shifted by some positions. This follows LeanLTL's
`LTL.sat`, which cannot be imported here because it pins an older Lean. -/
public def Holds (w : Nat → State) : Formula → Prop
  | .True => True
  | .Atom a => Observed (w 0) a
  | .Not f => ¬ Holds w f
  | .And f g => Holds w f ∧ Holds w g
  | .Next f => Holds (fun n => w (n + 1)) f
  | .Until f g => ∃ i, Holds (fun n => w (n + i)) g ∧ ∀ j < i, Holds (fun n => w (n + j)) f

/-- The trace of a run from position `k` on. -/
public noncomputable def suffix (run : Run) (schedule : Slice Step) (k : Nat) : Nat → State :=
  fun n => trace run schedule (k + n)

private theorem suffix_shift (run : Run) (schedule : Slice Step) (k i : Nat) :
    (fun n => suffix run schedule k (n + i)) = suffix run schedule (k + i) := by
  funext n; simp only [suffix]; congr 1; omega

/-- Positions past the end hold the final state, so clamping `k` to `len` changes nothing. -/
private theorem suffix_clamp (run : Run) (schedule : Slice Step) (k : Nat) :
    suffix run schedule (min k schedule.length) = suffix run schedule k := by
  funext n
  by_cases h : k ≤ schedule.length
  · simp [Nat.min_eq_left h]
  · simp only [suffix, Nat.min_eq_right (Nat.le_of_not_le h)]
    rw [trace_of_le run schedule (n := schedule.length + n) le_rfl (by omega),
      trace_of_le run schedule (n := k + n) le_rfl (by omega)]

private theorem suffix_last (run : Run) (schedule : Slice Step) {j : Nat}
    (h : schedule.length ≤ j) (x : Nat) :
    suffix run schedule (j + x) = suffix run schedule j := by
  rw [← suffix_clamp, Nat.min_eq_right (by omega), ← Nat.min_eq_right h, suffix_clamp]

private theorem holds_next (run : Run) (schedule : Slice Step) (k : Nat) (f : Formula) :
    Holds (suffix run schedule k) (.Next f) ↔ Holds (suffix run schedule (k + 1)) f := by
  simp only [Holds, suffix_shift]

private theorem holds_until (run : Run) (schedule : Slice Step) (k : Nat) (f g : Formula) :
    Holds (suffix run schedule k) (.Until f g) ↔
      ∃ i, Holds (suffix run schedule (k + i)) g ∧
        ∀ j < i, Holds (suffix run schedule (k + j)) f := by
  simp only [Holds, suffix_shift]

@[step]
private theorem observe_spec (s : State) (a : Atom) :
    observe s a ⦃ b => (b = true ↔ Observed s a) ⦄ := by
  rcases s with ⟨_, _, _ | _, _ | _, _ | _⟩ <;> cases a <;> simp [observe, Observed, eq_comm]

/-- `F` holds until `G` from position `j`, unrolled by one position. -/
private theorem until_unroll (F G : Nat → Prop) (j : Nat) :
    (∃ i, G (j + i) ∧ ∀ l < i, F (j + l)) ↔
      G j ∨ F j ∧ ∃ i, G (j + 1 + i) ∧ ∀ l < i, F (j + 1 + l) := by
  have e : ∀ x, j + 1 + x = j + (x + 1) := by omega
  simp only [e]
  constructor
  · rintro ⟨_ | i, hg, hf⟩
    · exact Or.inl hg
    · exact Or.inr ⟨hf 0 (by omega), i, hg, fun l hl => hf (l + 1) (by omega)⟩
  · rintro (hg | ⟨hf, i, hg, hfs⟩)
    · exact ⟨0, hg, by omega⟩
    · refine ⟨i + 1, hg, fun l hl => ?_⟩
      cases l with
      | zero => exact hf
      | succ l => exact hfs l (by omega)

/-- **The Rust evaluator implements LTL.** `sat` returns whether `f` holds on the
trace from position `i`. Induction on `f`; the `Until` loop is proved by
induction on `len - j`, using that the trace is constant from `len` on. -/
public theorem sat_spec (run : Run) (schedule : Slice Step) (f : Formula) (i : Std.Usize) :
    sat run schedule i f ⦃ b => (b = true ↔ Holds (suffix run schedule i.val) f) ⦄ := by
  have clamp : ∀ i : Std.Usize, ∃ p : Std.Usize,
      (if i < Slice.len schedule then ok i else ok (Slice.len schedule) : Result Std.Usize) =
        ok p ∧
      p.val = min i.val schedule.length ∧ p.val ≤ schedule.length := by
    intro i; split <;> refine ⟨_, rfl, ?_⟩ <;> scalar_tac
  induction f generalizing i <;> obtain ⟨p, hp, hpv, hpl⟩ := clamp i <;>
    rw [sat] <;> simp only [hp, bind_ok] <;> rw [← suffix_clamp, ← hpv]
  case True => simp [Holds]
  case Atom a => step*; simp_all [Holds, suffix]
  case Not f ih => step with ih p; simp [Holds, ← b_post]
  case And f g ihf ihg =>
    step with ihf p
    split
    · step with ihg p; simp_all [Holds]
    · simp_all [Holds]
  case Next f ih =>
    rw [holds_next]
    split
    · step*
    · simp only [bind_ok]
      have e : min (p.val + 1) schedule.length = (Slice.len schedule).val := by scalar_tac
      rw [← suffix_clamp, e]
      exact ih _
  case Until f g ihf ihg =>
    rw [holds_until]
    suffices ∀ k (j : Std.Usize), schedule.length - j.val = k → j.val ≤ schedule.length →
        sat_loop run schedule (Slice.len schedule) f g j ⦃ b => (b = true ↔
          ∃ i, Holds (suffix run schedule (j.val + i)) g ∧
            ∀ l < i, Holds (suffix run schedule (j.val + l)) f) ⦄ from this _ p rfl hpl
    have unroll := fun j => until_unroll (fun n => Holds (suffix run schedule n) f)
      (fun n => Holds (suffix run schedule n) g) j
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro j hk hj
    rw [sat_loop, unroll]
    step with ihg j
    split
    · rename_i hb; simp [b_post.mp hb]
    rename_i hb
    rw [b_post] at hb
    step with ihf j
    split
    · rename_i hb1
      rw [b1_post] at hb1
      split
      · simp only [Nat.add_assoc, suffix_last run schedule (j := j.val) (by scalar_tac)]
        simp [hb]
      · step
        apply WP.spec_mono (ih (k - 1) (by scalar_tac) j1 (by scalar_tac) (by scalar_tac))
        intro r hr
        simp [hr, hb, hb1, j1_post]
    · rename_i hb1
      rw [b1_post] at hb1
      simp [hb, hb1]

/-! ## G and W in terms of positions -/

/-- `G f`, written `¬(True U ¬f)` as in Rust `always`: `f` holds at every later position. -/
public theorem holds_always (run : Run) (schedule : Slice Step) (k : Nat) (f : Formula) :
    Holds (suffix run schedule k) (.Not (.Until .True (.Not f))) ↔
      ∀ i, Holds (suffix run schedule (k + i)) f := by
  simp [Holds, suffix_shift]

/-- `f W g`, written `(f U g) ∨ G f` as in Rust `weak_until`, holds if `g` or `f`
holds at every later position: either `f` always holds, or `g` holds at the
first position where `f` fails. -/
public theorem holds_weak_until (run : Run) (schedule : Slice Step) (k : Nat) (f g : Formula)
    (h : ∀ i, Holds (suffix run schedule (k + i)) g ∨ Holds (suffix run schedule (k + i)) f) :
    Holds (suffix run schedule k)
      (.Not (.And (.Not (.Until f g)) (.Not (.Not (.Until .True (.Not f)))))) := by
  classical
  have hG := holds_always run schedule k f
  simp only [Holds, suffix_shift] at hG ⊢
  rw [hG]
  by_cases hall : ∀ i, Holds (suffix run schedule (k + i)) f
  · simp [hall]
  · push Not at hall
    have hg := (h (Nat.find hall)).resolve_right (Nat.find_spec hall)
    have hf : ∀ j < Nat.find hall, Holds (suffix run schedule (k + j)) f := fun j hj => by
      simpa using Nat.find_min hall hj
    exact fun ⟨hn, _⟩ => hn ⟨_, hg, hf⟩

/-! ## The claims

Both claims evaluate a formula at position 0. The formulas are unfolded from
the Rust builders, and `sat_spec` turns the result into `Holds`. -/

/-- The Rust contract on `agreement`: `G (AliceDone ∧ BobDone → KeysAgree)`. -/
public theorem agreement.spec.proof (a b : Std.U32) (schedule : Slice Step) :
    agreement.spec a b schedule := by
  simp only [agreement.spec, agreement, atom, and, implies, always, eventually, «until», not,
    bind_ok]
  apply WP.spec_mono (sat_spec _ _ _ _)
  intro r hr
  simp only [agreement.post, Result.holds_ok, HaxProp.truth, hr]
  -- G: at every position, both keys are `key` once both are set.
  rw [holds_always]
  intro i
  obtain ⟨-, -, -, ha, -⟩ := inv_trace ⟨a, b⟩ schedule i
  rcases ha with ha | ⟨ha, hb⟩ <;> simp [Holds, Observed, suffix, *]

/-- The Rust contract on `bob_first`: `¬AliceDone W BobDone`. -/
public theorem bob_first.spec.proof (a b : Std.U32) (schedule : Slice Step) :
    bob_first.spec a b schedule := by
  simp only [bob_first.spec, bob_first, weak_until, or, and, atom, always, eventually, «until»,
    not, Formula.Insts.CoreCloneClone.clone, Atom.Insts.CoreCloneClone.clone, bind_ok]
  apply WP.spec_mono (sat_spec _ _ _ _)
  intro r hr
  simp only [bob_first.post, Result.holds_ok, HaxProp.truth, hr]
  -- W: at every position, B is done or A is not.
  apply holds_weak_until
  intro i
  obtain ⟨-, -, -, ha, -⟩ := inv_trace ⟨a, b⟩ schedule i
  rcases ha with ha | ⟨-, hb⟩ <;> simp [Holds, Observed, suffix, *]

/-- The Rust contract on `secret_until_response`: `¬AttackerHasKey W BobDone`. -/
public theorem secret_until_response.spec.proof (a b : Std.U32) (schedule : Slice Step) :
    secret_until_response.spec a b schedule := by
  simp only [secret_until_response.spec, secret_until_response, weak_until, or, and, atom, always,
    eventually, «until», not, Formula.Insts.CoreCloneClone.clone, Atom.Insts.CoreCloneClone.clone,
    bind_ok]
  apply WP.spec_mono (sat_spec _ _ _ _)
  intro r hr
  simp only [secret_until_response.post, Result.holds_ok, HaxProp.truth, hr]
  -- W: at every position, B is done or the eavesdropper has no key.
  apply holds_weak_until
  intro i
  obtain ⟨-, -, -, -, he⟩ := inv_trace ⟨a, b⟩ schedule i
  rcases he with he | ⟨-, hb⟩ <;> simp [Holds, Observed, suffix, *]

/-- The Rust contract on `leak`: `G (AttackerHasKey → KeyLeaked)`. -/
public theorem leak.spec.proof (a b : Std.U32) (schedule : Slice Step) :
    leak.spec a b schedule := by
  simp only [leak.spec, leak, atom, implies, and, always, eventually, «until», not, bind_ok]
  apply WP.spec_mono (sat_spec _ _ _ _)
  intro r hr
  simp only [leak.post, Result.holds_ok, HaxProp.truth, hr]
  -- G: at every position, the eavesdropper's key, if any, is B's key.
  rw [holds_always]
  intro i
  obtain ⟨-, -, -, -, he⟩ := inv_trace ⟨a, b⟩ schedule i
  rcases he with he | ⟨he, hb⟩ <;> simp [Holds, Observed, suffix, *]

end examples.dh.temporal
