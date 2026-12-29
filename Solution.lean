module

public import Cartesian
public import Square26
public import Square27
public import Cart27
public import Short
public import General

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
  exact Ruler.short_nominal h

theorem nominal (g n : Nat) (_p : 0 < g) (lo : g ≤ n) (hi : n ≤ 3*g) :
    Least Multiple g n (2*g+(n-g+1)/2) := by
  exact Ruler.nominal lo hi

theorem infeasible (g n : Nat) (p : 0 < n) (lo : n < g ∨ n < 2*g-2)
    (S : List Nat) (h : ∀ x ∈ S, x < n+g) : ¬ Survives S g n := by
  intro ok
  have b := Ruler.short_forced (g:=g) (n:=n) (S:=(· ∈ S)) p (by omega) h ok
  omega

theorem full_grid (g n : Nat) (lo : g ≤ n) (enough : 2*g-2 ≤ n) (hi : n < 2*g) :
    Least Survives g n (n+g) := by
  exact Ruler.short_minimum lo enough hi

theorem robust (g n : Nat) (p : 0 < g) (lo : 2*g ≤ n) (hi : n ≤ 5*g+1) :
    Least Survives g n (3*g+(n-2*g+1)/3) := by
  exact Ruler.dense p lo hi

theorem layout211 :
    ∃ S : List (Nat × Nat), S.Nodup ∧ S.length = 211 ∧
      (∀ z ∈ S, z.1 < 29 ∧ z.2 < 29) ∧ Square (· ∈ S) 26 := by
  obtain ⟨nd, len, fit, good, _⟩ := Ruler.Square26.planar211
  exact ⟨Ruler.Square26.field, nd, len, fit, good⟩

theorem layout218 :
    ∃ S : List (Nat × Nat), S.Nodup ∧ S.length = 218 ∧
      (∀ z ∈ S, z.1 < 30 ∧ z.2 < 30) ∧ Square (· ∈ S) 27 := by
  obtain ⟨nd, len, fit, good, _⟩ := Ruler.Square27.planar218
  exact ⟨Ruler.Square27.field, nd, len, fit, good⟩

theorem product_lower (n : Nat) (hn : n = 26 ∨ n = 27) (A B : List Nat)
    (ha : ∀ x ∈ A, x < n+3) (hb : ∀ y ∈ B, y < n+3)
    (ok : Square (fun p => p.1 ∈ A ∧ p.2 ∈ B) n) :
    225 ≤ A.length * B.length := by
  have m := Ruler.cartesian_min hn ha hb ok
  rw [Ruler.cart_len] at m
  exact m

theorem product_upper (n : Nat) (hn : n = 26 ∨ n = 27) :
    ∃ A : List Nat, A.Nodup ∧ A.length = 15 ∧ (∀ x ∈ A, x < n+3) ∧
      Square (fun p => p.1 ∈ A ∧ p.2 ∈ A) n := by
  rcases hn with rfl | rfl
  · refine ⟨Ruler.axisC, by decide, by decide, by simp [Ruler.axisC], ?_⟩
    have h := Ruler.plane_survives Ruler.panel_safe
    simp only [Ruler.panel, Ruler.cart_mem] at h
    exact h
  · exact ⟨Ruler.Cart27.axis, by decide, by decide, by simp [Ruler.Cart27.axis],
      Ruler.Cart27.product_safe⟩

end RulersAudit
