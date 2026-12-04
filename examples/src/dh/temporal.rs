//! Linear temporal logic over runs of the Diffie–Hellman exchange.
//!
//! A run starts in the initial [`State`] and applies the steps of a schedule
//! in order. A step whose party cannot act leaves the state unchanged, so
//! every schedule is a valid run. The network delivers honestly, and an
//! eavesdropper reads it: [`Step::Eavesdrop`] runs the attack of
//! [`eavesdrop`](super::arith::eavesdrop) on the public keys it has seen.
//!
//! [`sat`] is the standard semantics of LTL on the infinite trace that
//! repeats the last state forever. Lean proves that it agrees with the
//! textbook semantics on that trace, and proves the claims at the end.

// Explicit matches translate directly to Aeneas.
#![allow(clippy::question_mark, clippy::redundant_pattern_matching)]

use super::arith::{eavesdrop, public_key, shared_key};

/// One party's action, or the eavesdropper's.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug))]
pub enum Step {
    /// A sends `g^a`.
    AliceSend,
    /// B receives `g^a`, sends `g^b` and computes its key.
    BobRespond,
    /// A receives `g^b` and computes its key.
    AliceFinish,
    /// The eavesdropper computes a key from `g^a` and `g^b` once both are on
    /// the network.
    Eavesdrop,
}

/// The parties' keys, the messages on the network and the eavesdropper's key.
#[derive(Clone, Copy)]
pub struct State {
    pub to_bob: Option<u64>,
    pub to_alice: Option<u64>,
    pub alice_key: Option<u64>,
    pub bob_key: Option<u64>,
    pub attacker_key: Option<u64>,
}

fn initial() -> State {
    State {
        to_bob: None,
        to_alice: None,
        alice_key: None,
        bob_key: None,
        attacker_key: None,
    }
}

fn step(s: State, a: u32, b: u32, action: Step) -> State {
    match action {
        Step::AliceSend => match s.to_bob {
            None => State {
                to_bob: Some(public_key(a)),
                ..s
            },
            Some(_) => s,
        },
        Step::BobRespond => match (s.to_bob, s.bob_key) {
            (Some(m), None) => State {
                to_alice: Some(public_key(b)),
                bob_key: Some(shared_key(m, b)),
                ..s
            },
            _ => s,
        },
        Step::AliceFinish => match (s.to_alice, s.alice_key) {
            (Some(m), None) => State {
                alice_key: Some(shared_key(m, a)),
                ..s
            },
            _ => s,
        },
        Step::Eavesdrop => match (s.to_bob, s.to_alice, s.attacker_key) {
            (Some(x), Some(y), None) => State {
                attacker_key: eavesdrop(x, y),
                ..s
            },
            _ => s,
        },
    }
}

/// A run with secrets `a` and `b`. Position `i` is the state after the
/// first `i` steps; positions after the last step repeat the final state.
#[derive(Clone, Copy)]
pub struct Run {
    pub a: u32,
    pub b: u32,
}

/// The state at position `i` of `run` under `schedule`.
fn state(run: Run, schedule: &[Step], i: usize) -> State {
    let mut s = initial();
    let mut j = 0;
    while j < i && j < schedule.len() {
        s = step(s, run.a, run.b, schedule[j]);
        j += 1;
    }
    s
}

/// An observation of one state.
#[derive(Clone)]
#[cfg_attr(not(hax), derive(Debug))]
pub enum Atom {
    AliceDone,
    BobDone,
    /// Both parties have a key, and the keys are equal.
    KeysAgree,
    /// The eavesdropper has a key.
    AttackerHasKey,
    /// The eavesdropper and B have a key, and the keys are equal.
    KeyLeaked,
}

fn observe(s: &State, atom: &Atom) -> bool {
    match atom {
        Atom::AliceDone => match s.alice_key {
            Some(_) => true,
            None => false,
        },
        Atom::BobDone => match s.bob_key {
            Some(_) => true,
            None => false,
        },
        Atom::KeysAgree => match (s.alice_key, s.bob_key) {
            (Some(x), Some(y)) => x == y,
            _ => false,
        },
        Atom::AttackerHasKey => match s.attacker_key {
            Some(_) => true,
            None => false,
        },
        Atom::KeyLeaked => match (s.attacker_key, s.bob_key) {
            (Some(x), Some(y)) => x == y,
            _ => false,
        },
    }
}

/// An LTL formula. The other operators are defined below from these.
#[derive(Clone)]
#[cfg_attr(not(hax), derive(Debug))]
pub enum Formula {
    True,
    Atom(Atom),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    /// The formula holds at the next position.
    Next(Box<Formula>),
    /// The second formula holds at some position from now on, and the first
    /// holds at every position before it.
    Until(Box<Formula>, Box<Formula>),
}

pub fn atom(a: Atom) -> Formula {
    Formula::Atom(a)
}
pub fn not(f: Formula) -> Formula {
    Formula::Not(Box::new(f))
}
pub fn and(f: Formula, g: Formula) -> Formula {
    Formula::And(Box::new(f), Box::new(g))
}
pub fn or(f: Formula, g: Formula) -> Formula {
    not(and(not(f), not(g)))
}
pub fn implies(f: Formula, g: Formula) -> Formula {
    not(and(f, not(g)))
}
pub fn until(f: Formula, g: Formula) -> Formula {
    Formula::Until(Box::new(f), Box::new(g))
}
/// `F f`: `f` holds at some position from now on.
pub fn eventually(f: Formula) -> Formula {
    until(Formula::True, f)
}
/// `G f`: `f` holds at every position from now on.
pub fn always(f: Formula) -> Formula {
    not(eventually(not(f)))
}
/// `f W g`: `f` holds until `g` holds, or forever.
pub fn weak_until(f: Formula, g: Formula) -> Formula {
    or(until(f.clone(), g), always(f))
}

/// Whether `f` holds at position `i` of `run` under `schedule`. Every
/// position from `last = schedule.len()` on has the final state, so the
/// search for a position that satisfies the right side of `Until` stops there.
pub fn sat(run: Run, schedule: &[Step], i: usize, f: &Formula) -> bool {
    let last = schedule.len();
    let i = if i < last { i } else { last };
    match f {
        Formula::True => true,
        Formula::Atom(a) => observe(&state(run, schedule, i), a),
        Formula::Not(f) => !sat(run, schedule, i, f),
        Formula::And(f, g) => sat(run, schedule, i, f) && sat(run, schedule, i, g),
        Formula::Next(f) => sat(run, schedule, if i < last { i + 1 } else { last }, f),
        Formula::Until(f, g) => {
            let mut j = i;
            loop {
                if sat(run, schedule, j, g) {
                    return true;
                }
                if !sat(run, schedule, j, f) || j >= last {
                    return false;
                }
                j += 1;
            }
        }
    }
}

/// **Agreement.** `G (AliceDone ∧ BobDone → KeysAgree)` for all secrets and
/// every schedule.
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub fn agreement(a: u32, b: u32, schedule: &[Step]) -> bool {
    let run = Run { a, b };
    let both_done = and(atom(Atom::AliceDone), atom(Atom::BobDone));
    sat(
        run,
        schedule,
        0,
        &always(implies(both_done, atom(Atom::KeysAgree))),
    )
}

/// **Order.** `¬AliceDone W BobDone`: A does not finish before B has
/// finished, for all secrets and every schedule.
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub fn bob_first(a: u32, b: u32, schedule: &[Step]) -> bool {
    let run = Run { a, b };
    sat(
        run,
        schedule,
        0,
        &weak_until(not(atom(Atom::AliceDone)), atom(Atom::BobDone)),
    )
}

/// **Secrecy until B responds.** `¬AttackerHasKey W BobDone`: the
/// eavesdropper has no key before B has finished, for all secrets and every
/// schedule.
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub fn secret_until_response(a: u32, b: u32, schedule: &[Step]) -> bool {
    let run = Run { a, b };
    sat(
        run,
        schedule,
        0,
        &weak_until(not(atom(Atom::AttackerHasKey)), atom(Atom::BobDone)),
    )
}

/// **Leak.** `G (AttackerHasKey → KeyLeaked)`: every key that the
/// eavesdropper computes is B's key, for all secrets and every schedule.
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub fn leak(a: u32, b: u32, schedule: &[Step]) -> bool {
    let run = Run { a, b };
    sat(
        run,
        schedule,
        0,
        &always(implies(atom(Atom::AttackerHasKey), atom(Atom::KeyLeaked))),
    )
}
