module

public import RustExamples.Gen.Specs

/-! # Diffie–Hellman secrecy against a Dolev–Yao attacker

The statement is the hax contract on `secrecy` in `examples/src/dh/symbolic.rs`.
The proof follows [metareflection/dolev-yao](https://github.com/metareflection/dolev-yao):

1. `Derivable S t`: the attacker can build `t` from the list `S`. It is that
   library's relation (projection, pairing, encryption, decryption) with the
   rules for attacker names, the generator and exponentiation added.
2. `guarded t`: every secret in `t` sits under encryption with the session
   key, and every power has at most one of the secret exponents.
3. `guarded_of_derivable`: if `S` is guarded, every derivable term is guarded.
4. `derive_sound`: what the Rust `derive` returns is derivable, and it never fails.

The transcript is guarded, but the message and the key are not, so the
attacker cannot derive them.
-/

open Aeneas Aeneas.Std Result

namespace examples.dh.symbolic

deriving instance DecidableEq for Term

/-! ### The Rust functions as Lean functions -/

/-- The Rust `exp`: `t^x`, with `x` inserted into the sorted exponents of `t`. -/
private def expN : Term → Std.U8 → Term
  | .Exp b y, x => if x < y then .Exp (expN b x) y else .Exp (.Exp b y) x
  | t, x => .Exp t x

private theorem clone_ok (t : Term) : Term.Insts.CoreCloneClone.clone t = ok t := by
  induction t <;> rw [Term.Insts.CoreCloneClone.clone] <;>
    simp_all [core.clone.impls.CloneU8.clone, lift]

/-- The Rust `==` on terms is structural equality. -/
private theorem eq_ok (a b : Term) :
    Term.Insts.CoreCmpPartialEqTerm.eq a b = ok (decide (a = b)) := by
  induction a generalizing b <;> cases b <;> rw [Term.Insts.CoreCmpPartialEqTerm.eq] <;> simp_all
  all_goals (split <;> simp_all)

private theorem exp_ok (t : Term) (x : Std.U8) : exp t x = ok (expN t x) := by
  induction t <;> rw [exp] <;> simp_all [clone_ok, expN]
  split <;> simp_all

/-- A's session key `(g^a)^b`, with its exponents in sorted order. -/
private def key : Term := .Exp (.Exp .Generator A) B

/-! ### The attacker -/

/-- `Derivable S t`: the attacker can build `t` from the terms in `S`. The first
six rules are those of the library; `attacker`, `gen` and `exp` add the
attacker's own names, the generator and exponentiation by a known name. -/
private inductive Derivable (S : List Term) : Term → Prop where
  | ax {t} : t ∈ S → Derivable S t
  | fst {t₁ t₂} : Derivable S (.Pair t₁ t₂) → Derivable S t₁
  | snd {t₁ t₂} : Derivable S (.Pair t₁ t₂) → Derivable S t₂
  | pair {t₁ t₂} : Derivable S t₁ → Derivable S t₂ → Derivable S (.Pair t₁ t₂)
  | enc {m k} : Derivable S m → Derivable S k → Derivable S (.Enc m k)
  | dec {m k} : Derivable S (.Enc m k) → Derivable S k → Derivable S m
  | attacker {n} : n ≠ A → n ≠ B → n ≠ MESSAGE → Derivable S (.Name n)
  | gen : Derivable S .Generator
  | exp {t x} : Derivable S t → Derivable S (.Name x) → Derivable S (expN t x)

/-! ### The guarded invariant -/

/-- The secret exponents `a` and `b`. -/
private def secretExp (x : Std.U8) : Bool := x == A || x == B

/-- The number of secret exponents in the chain of powers at the top of a term. -/
private def secretExps : Term → Nat
  | .Exp t x => secretExps t + if secretExp x then 1 else 0
  | _ => 0

/-- The library's `guarded secret key`, for this protocol: no secret name
appears, every power has at most one secret exponent (so `g^a` and `g^b` are
guarded but the key `g^ab` is not), and an encryption is guarded if its key is
the session key or both its parts are guarded. -/
private def guarded : Term → Prop
  | .Name n => n ≠ A ∧ n ≠ B ∧ n ≠ MESSAGE
  | .Generator => True
  | .Exp t x => guarded t ∧ secretExps (.Exp t x) ≤ 1
  | .Pair t₁ t₂ => guarded t₁ ∧ guarded t₂
  | .Enc m k => k = key ∨ (guarded m ∧ guarded k)

private theorem key_not_guarded : ¬ guarded key := by
  simp [guarded, key, secretExps, secretExp, A, B]

/-- Raising a guarded term to a public exponent keeps it guarded and does not
change its number of secret exponents. -/
private theorem guarded_expN {t : Term} {x : Std.U8} (ht : guarded t) (hx : ¬ secretExp x) :
    guarded (expN t x) ∧ secretExps (expN t x) = secretExps t := by
  induction t with
  | Exp b y ih =>
    simp only [expN]
    split
    · obtain ⟨g, c⟩ := ih ht.1
      exact ⟨⟨g, by simpa [secretExps, c] using ht.2⟩, by simp [secretExps, c]⟩
    · exact ⟨⟨ht, by simpa [secretExps, hx] using ht.2⟩, by simp [secretExps, hx]⟩
  | _ => simp_all [expN, guarded, secretExps]

/-- **Invariant preservation.** If every term in `S` is guarded, every term
derivable from `S` is guarded. As in the library, `dec` is the critical case:
decrypting under the session key needs the key, which is not guarded. The
other critical case is `exp`: a known exponent is a guarded name, hence not
secret, so the power keeps its single secret exponent. -/
private theorem guarded_of_derivable {S : List Term} {t : Term}
    (hd : Derivable S t) (hs : ∀ s ∈ S, guarded s) : guarded t := by
  induction hd with
  | ax hmem => exact hs _ hmem
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2
  | pair _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | enc _ _ ih₁ ih₂ => exact Or.inr ⟨ih₁, ih₂⟩
  | dec _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨hm, _⟩
    · exact absurd ih₂ key_not_guarded
    · exact hm
  | attacker ha hb hm => exact ⟨ha, hb, hm⟩
  | gen => trivial
  | exp _ _ iht ihx => exact (guarded_expN iht (by simp_all [secretExp, guarded])).1

/-! ### The Rust attacker is a Dolev–Yao attacker -/

/-- The Rust `derive` does not fail, and every term it returns is derivable.
By induction on the recipe; each case matches one rule of `Derivable`. -/
private theorem derive_sound (view : Slice Term) (r : Recipe) :
    ∃ o, derive view r = ok o ∧ ∀ t, o = some t → Derivable view.val t := by
  induction r with
  | Observe i =>
    rw [derive]
    split
    · have hi : i.val < view.val.length := by scalar_tac
      simp [Slice.index_usize, clone_ok, hi]
      exact Derivable.ax (List.getElem_mem hi)
    · simp
  | Name n => rw [derive]; split_ifs <;> simp_all [Derivable.attacker]
  | Generator => simp [derive, Derivable.gen]
  | Pair l r ihl ihr =>
    obtain ⟨ol, hl, sl⟩ := ihl; obtain ⟨or, hr, sr⟩ := ihr
    rw [derive]; simp only [hl, hr]
    cases ol <;> cases or <;> simp_all [Derivable.pair]
  | Encrypt m k ihm ihk =>
    obtain ⟨om, hm, sm⟩ := ihm; obtain ⟨ok, hk, sk⟩ := ihk
    rw [derive]; simp only [hm, hk]
    cases om <;> cases ok <;> simp_all [Derivable.enc]
  | First p ih =>
    obtain ⟨o, h, s⟩ := ih
    rw [derive]; simp only [h]
    rcases o with _ | (_ | _ | _ | _ | _) <;> simp
    exact Derivable.fst (s _ rfl)
  | Second p ih =>
    obtain ⟨o, h, s⟩ := ih
    rw [derive]; simp only [h]
    rcases o with _ | (_ | _ | _ | _ | _) <;> simp
    exact Derivable.snd (s _ rfl)
  | Decrypt c k ihc ihk =>
    obtain ⟨oc, hc, sc⟩ := ihc; obtain ⟨ok, hk, sk⟩ := ihk
    rw [derive]; simp only [hc, hk]
    rcases oc with _ | (_ | _ | _ | _ | _) <;> simp
    rcases ok with _ | _ <;> simp [eq_ok]
    split <;> simp_all
    exact Derivable.dec sc sk
  | Exp t x iht ihx =>
    obtain ⟨ot, ht, st⟩ := iht; obtain ⟨ox, hx, sx⟩ := ihx
    rw [derive]; simp only [ht, hx]
    rcases ot with _ | _ <;> rcases ox with _ | (_ | _ | _ | _ | _) <;> simp [exp_ok]
    exact Derivable.exp (st _ rfl) (sx _ rfl)

/-! ### Secrecy -/

/-- The transcript is `[g^a, g^b, Enc MESSAGE key]`, and it is guarded. -/
private theorem transcript_guarded : ∃ v, transcript = ok v ∧ ∀ s ∈ v.val, guarded s := by
  simp [transcript, session_key, exp_ok, expN, key, alloc.vec.Vec.push, A, B,
    U32.max, U32.numBits, guarded, secretExps, secretExp, MESSAGE]

/-- The Rust contract on `secrecy`: what the attacker derives is guarded, and
neither the message nor the key is. -/
public theorem secrecy.spec.proof (recipe : Recipe) : secrecy.spec recipe := by
  obtain ⟨v, hv, hs⟩ := transcript_guarded
  obtain ⟨o, ho, hsound⟩ := derive_sound (alloc.vec.Vec.deref v) recipe
  have hk : expN (expN .Generator B) A = key := by simp [expN, key, A, B]
  simp [secrecy.spec, secrecy, session_key, exp_ok, hv, ho, hk]
  cases o with
  | none => simp [HaxProp.truth]
  | some t =>
    have g := guarded_of_derivable (hsound t rfl) (by simpa [alloc.vec.Vec.deref] using hs)
    have h1 : t ≠ .Name MESSAGE := by rintro rfl; simp [guarded] at g
    have h2 : t ≠ key := by rintro rfl; exact key_not_guarded g
    simp [eq_ok, h1, h2, HaxProp.truth]

end examples.dh.symbolic
