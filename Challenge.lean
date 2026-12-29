module

public import Std

@[expose] public section

namespace RulersAudit

/-- Each lag has g distinct starting positions. Zero counts distinct loops.
For a positive range this row follows from the first positive lag. -/
def Multiple (S : List Nat) (g n : Nat) : Prop :=
  ∀ d : Nat, d ≤ n → ∃ x : Fin g → Nat,
    (∀ i, x i ∈ S ∧ x i + d ∈ S) ∧ ∀ i j, x i = x j → i = j

/-- A failure list can name any locations, including the two ends.
Repeated or empty locations do not increase the damage. -/
def Survives (S : List Nat) (g n : Nat) : Prop :=
  ∀ F : List Nat, F.length < g → ∀ d : Nat, 0 < d → d ≤ n →
    ∃ x, x ∈ S ∧ x+d ∈ S ∧ x ∉ F ∧ x+d ∉ F

/-- The least list length admitting such a layout in [0,n+g).
Repeated locations are allowed but do not help either test. -/
def Least (test : List Nat → Nat → Nat → Prop) (g n size : Nat) : Prop :=
  (∃ S : List Nat, S.length = size ∧ (∀ x ∈ S, x < n+g) ∧ test S g n) ∧
  ∀ S : List Nat, (∀ x ∈ S, x < n+g) → test S g n → size ≤ S.length

/-- All signed integer vectors in the square of radius n except zero
remain measurable after any list of at most eight site failures. -/
def Square (occupied : Nat × Nat → Prop) (n : Nat) : Prop :=
  ∀ F : List (Nat × Nat), F.length < 9 → ∀ d e : Int,
    d.natAbs ≤ n → e.natAbs ≤ n → (d ≠ 0 ∨ e ≠ 0) →
    ∃ u v, occupied u ∧ occupied v ∧
      ((v.1 : Int) = (u.1 : Int)+d ∧ (v.2 : Int) = (u.2 : Int)+e) ∧ u ∉ F ∧ v ∉ F

theorem nominal_short (g n : Nat) (_p : 0 < n) (h : n < g) :
    Least Multiple g n (n+g) := by
  sorry

theorem nominal (g n : Nat) (_p : 0 < g) (lo : g ≤ n) (hi : n ≤ 3*g) :
    Least Multiple g n (2*g+(n-g+1)/2) := by
  sorry

theorem infeasible (g n : Nat) (p : 0 < n) (lo : n < g ∨ n < 2*g-2)
    (S : List Nat) (h : ∀ x ∈ S, x < n+g) : ¬ Survives S g n := by
  sorry

theorem full_grid (g n : Nat) (lo : g ≤ n) (enough : 2*g-2 ≤ n) (hi : n < 2*g) :
    Least Survives g n (n+g) := by
  sorry

theorem robust (g n : Nat) (p : 0 < g) (lo : 2*g ≤ n) (hi : n ≤ 5*g+1) :
    Least Survives g n (3*g+(n-2*g+1)/3) := by
  sorry

theorem layout211 :
    ∃ S : List (Nat × Nat), S.Nodup ∧ S.length = 211 ∧
      (∀ z ∈ S, z.1 < 29 ∧ z.2 < 29) ∧ Square (· ∈ S) 26 := by
  sorry

theorem layout218 :
    ∃ S : List (Nat × Nat), S.Nodup ∧ S.length = 218 ∧
      (∀ z ∈ S, z.1 < 30 ∧ z.2 < 30) ∧ Square (· ∈ S) 27 := by
  sorry

theorem product_lower (n : Nat) (hn : n = 26 ∨ n = 27) (A B : List Nat)
    (ha : ∀ x ∈ A, x < n+3) (hb : ∀ y ∈ B, y < n+3)
    (ok : Square (fun p => p.1 ∈ A ∧ p.2 ∈ B) n) :
    225 ≤ A.length * B.length := by
  sorry

theorem product_upper (n : Nat) (hn : n = 26 ∨ n = 27) :
    ∃ A : List Nat, A.Nodup ∧ A.length = 15 ∧ (∀ x ∈ A, x < n+3) ∧
      Square (fun p => p.1 ∈ A ∧ p.2 ∈ A) n := by
  sorry

end RulersAudit
