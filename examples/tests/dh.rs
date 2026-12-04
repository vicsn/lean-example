//! Fuzz tests for the three Diffie–Hellman claims, and the checks that each
//! claim can fail: the Lean proofs show that these failures cannot happen.

use examples::dh::{arith, symbolic, temporal};
use proptest::prelude::*;
use symbolic::{Recipe, Term};
use temporal::Step;

fn recipe() -> impl Strategy<Value = Recipe> {
    let leaf = prop_oneof![
        (0usize..4).prop_map(Recipe::Observe),
        any::<u8>().prop_map(Recipe::Name),
        Just(Recipe::Generator),
    ];
    leaf.prop_recursive(6, 64, 2, |inner| {
        let b = |r: Recipe| Box::new(r);
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(move |(l, r)| Recipe::Pair(b(l), b(r))),
            inner.clone().prop_map(move |p| Recipe::First(b(p))),
            inner.clone().prop_map(move |p| Recipe::Second(b(p))),
            (inner.clone(), inner.clone()).prop_map(move |(m, k)| Recipe::Encrypt(b(m), b(k))),
            (inner.clone(), inner.clone()).prop_map(move |(c, k)| Recipe::Decrypt(b(c), b(k))),
            (inner.clone(), inner).prop_map(move |(t, x)| Recipe::Exp(b(t), b(x))),
        ]
    })
}

fn honest_step() -> impl Strategy<Value = Step> {
    prop_oneof![
        Just(Step::AliceSend),
        Just(Step::BobRespond),
        Just(Step::AliceFinish)
    ]
}

fn step() -> impl Strategy<Value = Step> {
    prop_oneof![honest_step(), Just(Step::Eavesdrop)]
}

/// The eavesdropper searches exponents up to `a`, so tests that run it keep `a` small.
const SMALL: u32 = 1 << 10;

proptest! {
    #[test]
    fn arith_agreement(a: u32, b: u32) {
        prop_assert!(arith::agreement(a, b));
    }

    #[test]
    fn arith_key_recovery(a in 0..SMALL, b: u32) {
        prop_assert!(arith::key_recovery(a, b));
    }

    #[test]
    fn symbolic_secrecy(r in recipe()) {
        prop_assert!(symbolic::secrecy(&r));
    }

    #[test]
    fn temporal_claims(a: u32, b: u32, schedule in prop::collection::vec(honest_step(), 0..8)) {
        prop_assert!(temporal::agreement(a, b, &schedule));
        prop_assert!(temporal::bob_first(a, b, &schedule));
        prop_assert!(temporal::secret_until_response(a, b, &schedule));
        prop_assert!(temporal::leak(a, b, &schedule));
    }

    #[test]
    fn temporal_claims_with_eavesdropper(
        a in 0..SMALL,
        b: u32,
        schedule in prop::collection::vec(step(), 0..8),
    ) {
        prop_assert!(temporal::agreement(a, b, &schedule));
        prop_assert!(temporal::bob_first(a, b, &schedule));
        prop_assert!(temporal::secret_until_response(a, b, &schedule));
        prop_assert!(temporal::leak(a, b, &schedule));
    }
}

#[test]
fn pow_mod_small() {
    assert_eq!(arith::pow_mod(3, 0), 1);
    assert_eq!(arith::pow_mod(3, 5), 243);
    assert_eq!(arith::pow_mod(arith::P + 3, 5), 243);
    assert_eq!(arith::pow_mod(arith::P - 1, 3), arith::P - 1);
}

#[test]
fn symbolic_delivery() {
    assert_eq!(
        symbolic::bob_receives(),
        Some(Term::Name(symbolic::MESSAGE))
    );
}

/// With either secret exponent the attacker learns the message, so the
/// secrecy claim depends on the secrets staying out of its reach.
#[test]
fn symbolic_secret_exponent_breaks_secrecy() {
    let view = symbolic::transcript();
    let b = |r: Recipe| Box::new(r);
    // Decrypt(c, (g^a)^b) with b supplied directly; `derive` refuses the name.
    let key = Recipe::Exp(b(Recipe::Observe(0)), b(Recipe::Name(symbolic::B)));
    let attack = Recipe::Decrypt(b(Recipe::Observe(2)), b(key));
    assert_eq!(symbolic::derive(&view, &attack), None);
    let mut leaked = view.clone();
    leaked.push(Term::Name(symbolic::B));
    let key = Recipe::Exp(b(Recipe::Observe(0)), b(Recipe::Observe(3)));
    let attack = Recipe::Decrypt(b(Recipe::Observe(2)), b(key));
    assert_eq!(
        symbolic::derive(&leaked, &attack),
        Some(Term::Name(symbolic::MESSAGE))
    );
}

#[test]
fn temporal_operators() {
    use temporal::*;
    let schedule = [Step::AliceSend, Step::BobRespond, Step::AliceFinish];
    let run = Run { a: 5, b: 7 };
    assert!(sat(run, &schedule, 0, &eventually(atom(Atom::KeysAgree))));
    assert!(!sat(run, &schedule, 0, &atom(Atom::BobDone)));
    assert!(sat(run, &schedule, 2, &atom(Atom::BobDone)));
    assert!(!sat(run, &schedule, 0, &always(not(atom(Atom::AliceDone)))));
    // The final state repeats forever.
    assert!(sat(run, &schedule, 100, &always(atom(Atom::KeysAgree))));
    // A finishes before B in no schedule, so "A first" fails here.
    assert!(!sat(
        run,
        &schedule,
        0,
        &weak_until(not(atom(Atom::BobDone)), atom(Atom::AliceDone))
    ));
}

/// After B responds, the eavesdropper learns the key.
#[test]
fn temporal_eavesdropper_learns_key() {
    use temporal::*;
    let schedule = [
        Step::AliceSend,
        Step::Eavesdrop,
        Step::BobRespond,
        Step::Eavesdrop,
    ];
    let run = Run {
        a: 1000,
        b: 4_000_000_000,
    };
    assert!(!sat(run, &schedule, 2, &atom(Atom::AttackerHasKey)));
    assert!(sat(run, &schedule, 0, &eventually(atom(Atom::KeyLeaked))));
}
