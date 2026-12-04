//! Diffie–Hellman in the symbolic (Dolev–Yao) model.
//!
//! Terms are symbols, not numbers. The attacker knows everything it observed
//! and builds new terms with the operations in [`Recipe`]. The only equation
//! is the Diffie–Hellman equation: the exponents of a power commute, so
//! `(t^x)^y = (t^y)^x`. [`exp`] keeps the exponents of a power sorted, so
//! structural equality of terms is equality modulo this equation.
//!
//! The protocol: A sends `g^a`, B sends `g^b`, and A sends the message
//! encrypted under its key `(g^b)^a`. The attacker observes these three terms
//! (a passive network). It knows every name except the secrets `a`, `b` and
//! the message.

// Explicit matches and pushes translate directly to Aeneas. `vec![..]`
// would need `MaybeUninit`, which Aeneas does not model.
#![allow(clippy::question_mark, clippy::vec_init_then_push)]

/// A's secret exponent.
pub const A: u8 = 0;
/// B's secret exponent.
pub const B: u8 = 1;
/// The message that A encrypts under the shared key.
pub const MESSAGE: u8 = 2;

/// A symbolic term.
#[derive(Clone)]
#[cfg_attr(not(hax), derive(Debug))]
pub enum Term {
    /// An atomic name: a secret, a message or an attacker value.
    Name(u8),
    /// The group generator `g`.
    Generator,
    /// `base^exponent`. In a chain `((t^x)^y)^z`, `x <= y <= z`.
    Exp(Box<Term>, u8),
    Pair(Box<Term>, Box<Term>),
    /// Symmetric encryption of a message under a key.
    Enc(Box<Term>, Box<Term>),
}

/// Equal constructors with equal contents.
impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Name(x), Self::Name(y)) => *x == *y,
            (Self::Generator, Self::Generator) => true,
            (Self::Exp(t, x), Self::Exp(u, y)) => *x == *y && **t == **u,
            (Self::Pair(a, b), Self::Pair(c, d)) => **a == **c && **b == **d,
            (Self::Enc(a, b), Self::Enc(c, d)) => **a == **c && **b == **d,
            _ => false,
        }
    }
}

/// `t^x`, with `x` moved into its sorted place among the exponents of `t`.
pub fn exp(t: &Term, x: u8) -> Term {
    match t {
        Term::Exp(base, y) => {
            if x < *y {
                Term::Exp(Box::new(exp(base, x)), *y)
            } else {
                Term::Exp(Box::new(t.clone()), x)
            }
        }
        _ => Term::Exp(Box::new(t.clone()), x),
    }
}

/// The key that the owner of `secret` derives from its peer's public value.
pub fn session_key(peer: &Term, secret: u8) -> Term {
    exp(peer, secret)
}

/// The three terms on the network: `g^a`, `g^b` and the message under A's key.
pub fn transcript() -> Vec<Term> {
    let alice_share = exp(&Term::Generator, A);
    let bob_share = exp(&Term::Generator, B);
    let key = session_key(&bob_share, A);
    let ciphertext = Term::Enc(Box::new(Term::Name(MESSAGE)), Box::new(key));
    let mut view = Vec::new();
    view.push(alice_share);
    view.push(bob_share);
    view.push(ciphertext);
    view
}

/// What the attacker can do with the terms it knows.
#[cfg_attr(not(hax), derive(Debug, Clone))]
pub enum Recipe {
    /// The term at this index of the transcript.
    Observe(usize),
    /// A name of the attacker's own. The secret names are not available.
    Name(u8),
    Generator,
    Pair(Box<Recipe>, Box<Recipe>),
    First(Box<Recipe>),
    Second(Box<Recipe>),
    /// Encrypt the first term under the second.
    Encrypt(Box<Recipe>, Box<Recipe>),
    /// Decrypt the first term with the second; fails unless the second is
    /// the key of the first.
    Decrypt(Box<Recipe>, Box<Recipe>),
    /// Raise the first term to the second, which must be a name.
    Exp(Box<Recipe>, Box<Recipe>),
}

/// The term that `recipe` builds from `view`, if it succeeds.
pub fn derive(view: &[Term], recipe: &Recipe) -> Option<Term> {
    match recipe {
        Recipe::Observe(i) => {
            if *i < view.len() {
                Some(view[*i].clone())
            } else {
                None
            }
        }
        Recipe::Name(n) => {
            if *n == A || *n == B || *n == MESSAGE {
                None
            } else {
                Some(Term::Name(*n))
            }
        }
        Recipe::Generator => Some(Term::Generator),
        Recipe::Pair(l, r) => {
            let Some(l) = derive(view, l) else {
                return None;
            };
            let Some(r) = derive(view, r) else {
                return None;
            };
            Some(Term::Pair(Box::new(l), Box::new(r)))
        }
        Recipe::First(p) => match derive(view, p) {
            Some(Term::Pair(l, _)) => Some(*l),
            _ => None,
        },
        Recipe::Second(p) => match derive(view, p) {
            Some(Term::Pair(_, r)) => Some(*r),
            _ => None,
        },
        Recipe::Encrypt(m, k) => {
            let Some(m) = derive(view, m) else {
                return None;
            };
            let Some(k) = derive(view, k) else {
                return None;
            };
            Some(Term::Enc(Box::new(m), Box::new(k)))
        }
        Recipe::Decrypt(c, k) => {
            let Some(Term::Enc(m, key)) = derive(view, c) else {
                return None;
            };
            let Some(k) = derive(view, k) else {
                return None;
            };
            if *key == k { Some(*m) } else { None }
        }
        Recipe::Exp(t, x) => {
            let Some(t) = derive(view, t) else {
                return None;
            };
            let Some(Term::Name(x)) = derive(view, x) else {
                return None;
            };
            Some(exp(&t, x))
        }
    }
}

/// **Secrecy.** No recipe over the transcript yields the message or A's key.
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub fn secrecy(recipe: &Recipe) -> bool {
    let key = session_key(&exp(&Term::Generator, B), A);
    match derive(&transcript(), recipe) {
        Some(t) => !(t == Term::Name(MESSAGE)) && !(t == key),
        None => true,
    }
}

/// B decrypts A's message with its own key `(g^a)^b`.
pub fn bob_receives() -> Option<Term> {
    let view = transcript();
    let key = session_key(&view[0], B);
    match &view[2] {
        Term::Enc(m, k) => {
            if **k == key {
                Some((**m).clone())
            } else {
                None
            }
        }
        _ => None,
    }
}
