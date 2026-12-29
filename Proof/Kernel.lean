module
public import Std

@[expose] public section
namespace Factor

/-- For each required lag, a starting point remains after any two start
    coordinates are forbidden. This is precisely three distinct starts. -/
def Triple (s : List Nat) (n : Nat) : Prop :=
  ∀ d, 0 < d → d ≤ n → ∀ a b : Nat,
    ∃ x ∈ s, d+x ∈ s ∧ x ≠ a ∧ x ≠ b

def clear (m i : Nat) : Nat := m ^^^ (m &&& 2^i)

/-- All starts at d are contained in {a,b}. -/
def leaf (n m d a b : Nat) : Bool :=
  (0 < d) && (d ≤ n) &&
    ((clear (clear m a) b &&& (m >>> d)) == 0)

/-- Preorder certificate. Low 5 bits are a site or leaf tag 31.
    High 15 bits are the absent-child size (words), or d,a,b. -/
def check (n : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | f+1, lo, hi, r, c =>
    let i := c % 32
    if i = 31 then
      leaf n (if r = 0 then lo else lo ||| hi) ((c >>> 5) % 32)
        ((c >>> 10) % 32) ((c >>> 15) % 32)
    else
      let z := c >>> 20
      let k := ((c >>> 5) % 32768) * 20
      check n f lo (clear hi i) r (z % (2^k)) &&
      check n f (lo ||| 2^i) hi (r-1) (z >>> k)
end Factor
