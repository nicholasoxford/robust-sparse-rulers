module
public import Std
@[expose] public section
namespace Ruler

abbrev Sites := Nat → Prop
def Pairs (A : Sites) (d : Nat) {k : Nat} (f : Fin k → Nat) : Prop :=
  (∀ i, A (f i) ∧ A (f i + d)) ∧ ∀ i j, f i = f j → i = j

/-- Include zero (distinct loops), automatic for any nonempty range. -/
def Counts (A : Sites) (k n : Nat) : Prop :=
  ∀ d, d ≤ n → ∃ f : Fin k → Nat, Pairs A d f

/-- Equal lengths mean distinct starts also give distinct ends.
    The final clause excludes every start-end collision. -/
def Safe (A : Sites) (k n : Nat) : Prop :=
  ∀ d, 0 < d → d ≤ n → ∃ f : Fin k → Nat, Pairs A d f ∧
    ∀ i j, f i ≠ f j + d

def Product (A D : Sites) (m z : Nat) : Prop :=
  ∃ x u, A x ∧ D u ∧ z = m*x + u

def Cyclic (D : Sites) (m : Nat) : Prop :=
  (∀ x, D x → x < m) ∧
  ∀ r, 0 < r → r < m → ∃ u v, D u ∧ D v ∧ (u+r = v ∨ u+r = m+v)

theorem digit_unique {m x y u v : Nat} (hu : u < m) (hv : v < m)
    (e : m*x+u = m*y+v) : x = y ∧ u = v := by
  have eq := congrArg (· % m) e
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at eq
  exact ⟨Nat.mul_left_cancel (by omega : 0 < m) (by omega),eq⟩

private theorem nonzero_digit {A D : Sites} {m k n d q u v : Nat}
    (C : Counts A k n) (cy : Cyclic D m)
    (hu : D u) (hv : D v) (ne : u ≠ v)
    (eq : u+d = m*q+v) (bound : q ≤ n) :
    ∃ f : Fin k → Nat, Pairs (Product A D m) d f ∧ ∀ i j, f i ≠ f j + d := by
  obtain ⟨x,ends,inj⟩ := C q bound
  have rep (j : Fin k) : m*x j + u + d = m*(x j + q) + v := by
    rw [Nat.mul_add]; omega
  refine ⟨fun i => m*x i + u, ⟨?_,?_⟩,?_⟩
  · intro i
    exact ⟨⟨x i,u,(ends i).1,hu,rfl⟩,⟨x i+q,v,(ends i).2,hv,rep i⟩⟩
  · intro i j h
    exact inj i j (digit_unique (cy.1 _ hu) (cy.1 _ hu) h).1
  · intro i j h
    exact ne (digit_unique (cy.1 _ hu) (cy.1 _ hv) (h.trans (rep j))).2

/-- At residue zero alternate between two digits along each coarse path. -/
private theorem zero_digit {A D : Sites} {m k n q : Nat}
    (C : Counts A k n) (cy : Cyclic D m) (hm : 1 < m)
    (pos : 0 < q) (bound : q ≤ n) :
    ∃ f : Fin k → Nat, Pairs (Product A D m) (m*q) f ∧
      ∀ i j, f i ≠ f j + m*q := by
  obtain ⟨u,v,hu,hv,uv⟩ := cy.2 1 (by decide) hm
  have ne : u ≠ v := by omega
  let color := fun x : Nat => if (x/q)%2 = 0 then u else v
  have hc (z : Nat) : D (color z) := by unfold color; split <;> assumption
  have diff (z : Nat) : color (z+q) ≠ color z := by
    unfold color
    rw [Nat.add_div_right z pos]
    split <;> split <;> omega
  obtain ⟨x,ends,inj⟩ := C q bound
  have rep (j : Fin k) : m*x j + color (x j) + m*q = m*(x j + q) + color (x j) := by
    rw [Nat.mul_add]; omega
  refine ⟨fun i => m*x i + color (x i), ⟨?_,?_⟩,?_⟩
  · intro i
    exact ⟨⟨x i,_,(ends i).1,hc _,rfl⟩,⟨x i+q,_,(ends i).2,hc _,rep i⟩⟩
  · intro i j h
    exact inj i j (digit_unique (cy.1 _ (hc _)) (cy.1 _ (hc _)) h).1
  · intro i j h
    obtain ⟨e,w⟩ := digit_unique (cy.1 _ (hc (x i))) (cy.1 _ (hc (x j))) (h.trans (rep j))
    rw [e] at w
    exact diff _ w

theorem lift {A D : Sites} {m k n : Nat}
    (C : Counts A k n) (cy : Cyclic D m) (hm : 1 < m) :
    Safe (Product A D m) k (m*n) := by
  intro d hd h
  have e := Nat.div_add_mod d m
  have le := Nat.le_of_mul_le_mul_left
    (show m*(d/m) ≤ m*n by omega) (by omega : 0 < m)
  by_cases hr : d%m = 0
  · have pos : 0 < d/m := by
      apply Nat.pos_of_ne_zero; intro hq
      rw [hq, Nat.mul_zero] at e
      omega
    have r := zero_digit C cy hm pos le
    rwa [show m*(d/m) = d by omega] at r
  obtain ⟨u,v,hu,hv,hv'⟩ := cy.2 (d%m) (by omega) (Nat.mod_lt d (by omega))
  have ne : u ≠ v := by have := Nat.mod_lt d (by omega : 0 < m); omega
  rcases hv' with a|a
  · exact nonzero_digit C cy hu hv ne (by omega) le
  · have lt : d/m < n := by
      apply Classical.byContradiction; intro bad
      have := Nat.mul_le_mul_left m (show n ≤ d/m by omega)
      omega
    exact nonzero_digit (q := d/m+1) C cy hu hv ne (by rw [Nat.mul_add,Nat.mul_one]; omega) lt

end Ruler
