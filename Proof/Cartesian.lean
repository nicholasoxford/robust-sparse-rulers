module
public import Plane
public import Results
@[expose] public section
namespace Ruler

/-- Any two forbidden starts on one axis can be excluded by failing
    the corresponding sites in each of the first three cross sections. -/
theorem necessary {A B : List Nat} {n : Nat} (ha : ∀ x ∈ A, x < n+3)
    (hb : ∀ y ∈ B, y < n+3)
    (r : RectRobust (grid (· ∈ A) (· ∈ B)) 9 n n) :
    Factor.Triple A n ∧ Factor.Triple B n := by
  constructor
  · intro d p q a b
    let F := cart [a,b] [0,1,2]
    have sz : F.length < 9 := by unfold F; rw [cart_len]; simp
    obtain ⟨u,v,hu,hv,⟨e,f⟩,ok,_⟩ := r F sz d n (by omega) (by omega) (by omega)
    have t := hb v.2 hv.2
    have m : u.2 ∈ [0,1,2] := by simp; omega
    have avoid : u.1 ∉ [a,b] := fun h => ok (cart_mem.mpr ⟨h,m⟩)
    simp at avoid
    exact ⟨_,hu.1,by rw [show d+u.1=v.1 by omega]; exact hv.1,avoid⟩
  · intro d p q a b
    let F := cart [0,1,2] [a,b]
    have sz : F.length < 9 := by unfold F; rw [cart_len]; simp
    obtain ⟨u,v,hu,hv,⟨e,f⟩,ok,_⟩ := r F sz n d (by omega) (by omega) (by omega)
    have t := ha v.1 hv.1
    have m : u.1 ∈ [0,1,2] := by simp; omega
    have avoid : u.2 ∉ [a,b] := fun h => ok (cart_mem.mpr ⟨m,h⟩)
    simp at avoid
    exact ⟨_,hu.2,by rw [show d+u.2=v.2 by omega]; exact hv.2,avoid⟩

theorem cartesian_min {A B : List Nat} {n : Nat} (caseN : n = 26 ∨ n = 27)
    (ha : ∀ x ∈ A, x < n+3) (hb : ∀ y ∈ B, y < n+3)
    (r : RectRobust (grid (· ∈ A) (· ∈ B)) 9 n n) : 225 ≤ (cart A B).length := by
  obtain ⟨left,right⟩ := necessary ha hb r
  rw [cart_len]
  rcases caseN with rfl|rfl
  · exact Nat.mul_le_mul (Factor.lower26 A ha left) (Factor.lower26 B hb right)
  · exact Nat.mul_le_mul (Factor.lower27 A ha left) (Factor.lower27 B hb right)

end Ruler
