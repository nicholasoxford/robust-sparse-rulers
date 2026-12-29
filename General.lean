import Nominal
namespace Ruler

/-- The composed upgrade. A target k below b*g uses a subset of
    the core witnesses. The tail then needs only k witnesses. -/
theorem upgrade {A D : Sites} {g a b m n k H h : Nat}
    (C : Counts A g a) (hb : 0 < b) (cy : Cyclic D m) (hm : 1 < m)
    (le : k ≤ b*g) (size : n = m*(b*a)+H) (hh : 0 < h)
    (sep : h+k ≤ m*(b*a)+2) :
    Robust (fun z => Product (Product A (· < b) b) D m z ∨ Patch n k H h z) k n := by
  have all := lift (thicken C hb) cy hm
  have sub : Safe (Product (Product A (· < b) b) D m) k (m*(b*a)) := by
    intro d hd e
    obtain ⟨f,⟨ends,inj⟩,cross⟩ := all d hd e
    let j (i : Fin k) : Fin (b*g) := ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩
    refine ⟨fun i => f (j i), ⟨fun i => ends (j i),?_⟩,fun i l => cross (j i) (j l)⟩
    intro i l eq
    exact Fin.ext (congrArg (@Fin.val (b*g)) (inj (j i) (j l) eq))
  exact survives (patch sub size hh sep)

/-- When the seed is in its nominal footprint, check containment too. -/
theorem footprint {A D : Sites} {g a b m n k H h : Nat}
    (grid : ∀ x, A x → x < a+g) (cy : Cyclic D m)
    (fit : m*(b*(a+g)) ≤ n+k) (size : n = m*(b*a)+H)
    (sep : h+k ≤ m*(b*a)+2) (hk : 0 < k) (hh : 0 < H)
    (z : Nat) (hz : Product (Product A (· < b) b) D m z ∨ Patch n k H h z) :
    z < n+k := by
  rcases hz with ⟨y,v,⟨x,u,ax,bu,ey⟩,dv,rfl⟩|l|⟨j,i,_,hi,rfl⟩
  · have p := Nat.mul_le_mul_left b (show x+1 ≤ a+g from grid x ax)
    rw [Nat.mul_add,Nat.mul_one] at p
    have q := Nat.mul_le_mul_left m (show y+1 ≤ b*(a+g) by omega)
    rw [Nat.mul_add,Nat.mul_one] at q
    have := cy.1 v dv
    omega
  · omega
  · omega

#print axioms lift
#print axioms upgrade
#print axioms footprint
#print axioms dense
#print axioms nominal
end Ruler
