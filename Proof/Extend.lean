module
public import Lift
@[expose] public section
namespace Ruler

/-- Thickening replaces each coordinate by a full block.
    The output is an ordinary multiplicity guarantee. -/
theorem thicken {A : Sites} {g a b : Nat} (C : Counts A g a) (hb : 0 < b) :
    Counts (Product A (· < b) b) (b*g) (b*a) := by
  intro d hd
  have unit (i : Fin b) : ∃ f : Fin g → Nat,
      Pairs (Product A (· < b) b) d f ∧ ∀ j, f j % b = i.val := by
    let q := (i.val+d)/b
    let v := (i.val+d)%b
    have hv : v < b := Nat.mod_lt _ hb
    have eq : b*q+v=i.val+d := Nat.div_add_mod _ _
    have bound : q ≤ a := by
      apply Classical.byContradiction; intro bad
      have h := Nat.mul_le_mul_left b (show a+1 ≤ q by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    obtain ⟨x,hx,inj⟩ := C q bound
    refine ⟨fun j => b*x j+i.val,⟨?_,?_⟩,?_⟩
    · intro j
      refine ⟨⟨x j,i.val,(hx j).1,i.isLt,rfl⟩,⟨x j+q,v,(hx j).2,hv,?_⟩⟩
      dsimp only; rw [Nat.mul_add]; omega
    · intro j k e
      exact inj j k (digit_unique i.isLt i.isLt e).1
    · intro j
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  let F := fun i => Classical.choose (unit i)
  have spec (i) := Classical.choose_spec (unit i)
  let r : Fin (b*g) → Fin b := fun x => ⟨x.val%b,Nat.mod_lt _ hb⟩
  let t : Fin (b*g) → Fin g := fun x =>
    ⟨x.val/b,(Nat.div_lt_iff_lt_mul hb).2 (by exact Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm b g))⟩
  refine ⟨fun x => F (r x) (t x), fun x => (spec (r x)).1.1 (t x), ?_⟩
  intro x y e
  change F (r x) (t x) = F (r y) (t y) at e
  have er : r x = r y := Fin.ext <| ((spec (r x)).2 (t x)).symm.trans
    ((congrArg (· % b) e).trans ((spec (r y)).2 (t y)))
  rw [er] at e
  have et := (spec (r y)).1.2 _ _ e
  have dec (z : Fin (b*g)) : b*(t z).val + (r z).val = z.val := Nat.div_add_mod _ _
  apply Fin.ext
  rw [← dec x,← dec y,er,et]

def Patch (n k H h z : Nat) : Prop :=
  z < h+k-1 ∨ ∃ j i, h*j < H ∧ i < k ∧ z = n-h*j+i

theorem patch {A : Sites} {p k n H h : Nat}
    (C : Safe A k p) (size : n = p+H) (hh : 0 < h)
    (sep : h+k ≤ p+2) :
    Safe (fun z => A z ∨ Patch n k H h z) k n := by
  intro d pos bound
  by_cases e : d ≤ p
  · obtain ⟨f,⟨ends,inj⟩,cross⟩ := C d pos e
    exact ⟨f,⟨fun i => ⟨Or.inl (ends i).1,Or.inl (ends i).2⟩,inj⟩,cross⟩
  let j := (n-d)/h
  let r := (n-d)%h
  have hr : r < h := Nat.mod_lt _ hh
  have eq : h*j+r = n-d := Nat.div_add_mod _ _
  refine ⟨fun i => r+i.val,⟨?_,?_⟩,?_⟩
  · intro i
    dsimp only
    exact ⟨Or.inr (Or.inl (by omega)),Or.inr (Or.inr ⟨j,i.val,by omega,i.isLt,by omega⟩)⟩
  · intro i l e'
    dsimp only at e'; apply Fin.ext; omega
  · intro i l
    dsimp only; omega

/-- A list hitting every indexed pair must have at least k entries. -/
private theorem hits {k d : Nat} (f : Fin k → Nat)
    (inj : ∀ i j, f i = f j → i = j) (sep : ∀ i j, f i ≠ f j + d)
    (F : List Nat) (h : ∀ i, f i ∈ F ∨ f i+d ∈ F) : k ≤ F.length := by
  induction k generalizing F with
  | zero => omega
  | succ k ih =>
    let u : Fin (k+1) := ⟨k,by omega⟩
    let w : Fin k → Fin (k+1) := fun i => ⟨i.val,by omega⟩
    have ne (i : Fin k) : w i ≠ u := by intro eq; have ee : i.val = k := congrArg (@Fin.val (k+1)) eq; omega
    have winj (i j) (e : f (w i) = f (w j)) : i = j :=
      Fin.ext (congrArg (@Fin.val (k+1)) (inj _ _ e))
    obtain ⟨z,mem,hz⟩ : ∃ z ∈ F, z = f u ∨ z = f u+d := by
      rcases h u with e|e
      · exact ⟨_,e,Or.inl rfl⟩
      · exact ⟨_,e,Or.inr rfl⟩
    have sub (i : Fin k) : f (w i) ∈ F.erase z ∨ f (w i)+d ∈ F.erase z := by
      have ee : f (w i) ≠ f u := fun e => ne i (inj _ _ e)
      have := sep (w i) u
      have h' := sep u (w i)
      rw [List.mem_erase_of_ne (show f (w i) ≠ z by omega),
          List.mem_erase_of_ne (show f (w i)+d ≠ z by omega)]
      exact h (w i)
    have lo := ih (fun i => f (w i)) winj (fun i j => sep (w i) (w j)) (F.erase z) sub
    rw [List.length_erase_of_mem mem] at lo
    have nn : F ≠ [] := by intro he; simp [he] at mem
    have hp := List.length_pos_iff.mpr nn
    omega

theorem survives {A : Sites} {n k : Nat} (C : Safe A k n)
    (F : List Nat) (hf : F.length < k) (d : Nat) (pos : 0 < d) (b : d ≤ n) :
    ∃ x, A x ∧ A (x+d) ∧ x ∉ F ∧ x+d ∉ F := by
  obtain ⟨f,⟨ends,inj⟩,sep⟩ := C d pos b
  apply Classical.byContradiction
  intro bad
  apply Nat.not_le.mpr hf
  apply hits f inj sep F
  intro i
  by_cases e : f i ∈ F
  · exact Or.inl e
  · exact Or.inr (Classical.byContradiction fun m =>
      bad ⟨f i,(ends i).1,(ends i).2,e,m⟩)
end Ruler
