import Attainment
import Roots

namespace Factor

theorem lower {n : Nat} (h : Closed n 0 (2^(n+3)-1) 14)
    (s : List Nat) (hs : Fits s n) (ht : Triple s n) : 15 ≤ s.length := by
  apply Nat.le_of_not_lt
  intro hn
  apply h s s (by omega) _ ht
  intro x hx
  exact Or.inr ⟨hx, by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (hs x hx)⟩

theorem lower27 (s : List Nat) (hs : ∀ x ∈ s, x < 30)
    (ht : Triple s 27) : 15 ≤ s.length :=
  lower root27 s hs ht

theorem lower26 (s : List Nat) (hs : ∀ x ∈ s, x < 29)
    (ht : Triple s 26) : 15 ≤ s.length :=
  lower root26 s hs ht

theorem optimum27 : Attains A 27 ∧
    ∀ s, Fits s 27 → Triple s 27 → 15 ≤ s.length :=
  ⟨witness27, lower27⟩

theorem optimum26 : Attains C 26 ∧
    ∀ s, Fits s 26 → Triple s 26 → 15 ≤ s.length :=
  ⟨witness26, lower26⟩

#print axioms lower27
#print axioms lower26
#print axioms optimum27
#print axioms optimum26

end Factor
