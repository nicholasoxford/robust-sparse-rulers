import Nominal
namespace Ruler

/-- A cover of one requested lag by g grid sites is tight.
    Every site in that cover must be occupied. -/
private theorem tight {S : Sites} {g n d : Nat} (R : Robust S g n)
    (p : 0 < d) (q : d ≤ n) (F : List Nat) (len : F.length = g)
    (hit : ∀ x, S x → S (x+d) → x ∈ F ∨ x+d ∈ F) :
    ∀ z ∈ F, S z := by
  intro z hz
  have short : (F.erase z).length < g := by
    rw [List.length_erase_of_mem hz]
    have hp := List.length_pos_iff.mpr (show F ≠ [] by intro he; simp [he] at hz)
    omega
  obtain ⟨x,hx,hy,l,r⟩ := R _ short d p q
  rcases hit x hx hy with a|b
  · by_cases e : x = z
    · exact e ▸ hx
    exact (l ((List.mem_erase_of_ne e).mpr a)).elim
  · by_cases e : x+d = z
    · exact e ▸ hy
    exact (r ((List.mem_erase_of_ne e).mpr b)).elim

private theorem in_run {x a b : Nat} :
    x ∈ List.range' a b ↔ a ≤ x ∧ x < a+b := by
  simp only [List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i,hi,e⟩; omega
  · intro h; exact ⟨x-a,by omega,by omega⟩

/-- Any feasible short layout occupies the whole grid. -/
theorem short_forced {S : Sites} {g n : Nat} (p : 0 < n) (hi : n < 2*g)
    (G : ∀ x, S x → x < n+g) (R : Robust S g n) :
    g ≤ n ∧ 2*g-2 ≤ n ∧ ∀ x, x < n+g → S x := by
  have lo : g ≤ n := by
    apply Nat.le_of_not_lt
    intro bad
    have h : (List.range' 1 (g-1)).length < g := by rw [List.length_range']; omega
    obtain ⟨x,_,hy,l,r⟩ := R _ h n p (by omega)
    have := G _ hy
    simp only [in_run] at l r
    omega
  have bound : 2*g-2 ≤ n := by
    apply Nat.le_of_not_lt
    intro bad
    have h : (List.range' (g-1) (g-1)).length < g := by rw [List.length_range']; omega
    obtain ⟨x,_,hy,l,r⟩ := R _ h (g-1) (by omega) (by omega)
    have := G _ hy
    simp only [in_run] at l r
    omega
  refine ⟨lo,bound,?_⟩
  intro z hz
  by_cases left : z < g
  · apply tight R p (Nat.le_refl _) (List.range g) List.length_range _ z
    · exact List.mem_range.mpr left
    · intro x _ hy; have := G _ hy; exact Or.inl (List.mem_range.mpr (by omega))
  by_cases right : n ≤ z
  · apply tight R p (Nat.le_refl _) (List.range' n g) List.length_range' _ z
    · exact in_run.mpr ⟨right,hz⟩
    · intro x _ hy; exact Or.inr (in_run.mpr ⟨by omega,G _ hy⟩)
  apply tight R (by omega : 0 < g) lo (List.range' g g) List.length_range' _ z
  · exact in_run.mpr (by omega)
  · intro x _ hy; have := G _ hy; simp only [in_run]; omega

private theorem count_all (k : Nat) (S : List Nat) (all : ∀ x, x < k → x ∈ S) :
    k ≤ S.length := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    have last := all k (by omega)
    have lower := ih (S.erase k) (fun x hx =>
      (List.mem_erase_of_ne (show x ≠ k by omega)).mpr (all x (by omega)))
    rw [List.length_erase_of_mem last] at lower
    have hp := List.length_pos_iff.mpr (show S ≠ [] by intro he; simp [he] at last)
    omega

/-- Taking starts in alternate blocks of size d fits on a grid of
    at least 3g-2 sites even when d is small. -/
theorem full_safe {g n : Nat} (room : 2*g-2 ≤ n) : Safe (· < n+g) g n := by
  intro d p q
  let f (i : Fin g) := d*(i.val/d*2)+i.val%d
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i
    have e := Nat.div_add_mod i.val d
    simp only [f, ← Nat.mul_assoc]
    by_cases small : i.val < d
    · rw [Nat.div_eq_of_lt small, Nat.mul_zero, Nat.mod_eq_of_lt small]; omega
    omega
  · intro i j eq
    have h := digit_unique (Nat.mod_lt i.val p) (Nat.mod_lt j.val p) eq
    have u := Nat.div_add_mod i.val d
    have v := Nat.div_add_mod j.val d
    have same : i.val/d = j.val/d := by omega
    rw [same] at u
    apply Fin.ext; omega
  · intro i j eq
    have e : f j + d = d*(j.val/d*2+1)+j.val%d := by
      unfold f; rw [Nat.mul_add,Nat.mul_one]; omega
    have h := (digit_unique (Nat.mod_lt i.val p) (Nat.mod_lt j.val p) (eq.trans e)).1
    omega

theorem short_minimum {g n : Nat} (lo : g ≤ n) (room : 2*g-2 ≤ n) (hi : n < 2*g) :
    Minimum g n (n+g) := by
  constructor
  · refine ⟨List.range (n+g), List.length_range, fun _ hx => List.mem_range.mp hx, ?_⟩
    simpa only [List.mem_range] using
      (show Robust (· < n+g) g n from survives (full_safe room))
  · intro S G R
    exact count_all _ S (short_forced (by omega) hi G R).2.2

#print axioms short_forced
#print axioms short_minimum
/-- Lag n has just g possible starts. If n < g, the forced end
    blocks overlap and therefore fill the grid. -/
theorem short_nominal {g n : Nat} (hi : n < g) :
    NominalMinimum g n (n+g) := by
  constructor
  · refine ⟨List.range (n+g), List.length_range, fun _ hx => List.mem_range.mp hx, ?_⟩
    intro d hd
    refine ⟨fun i => i.val, ?_,fun _ _ e => Fin.ext e⟩
    intro i
    simp only [List.mem_range]
    omega
  · intro S G C
    obtain ⟨f,h,inj⟩ := C n (Nat.le_refl _)
    have small (i : Fin g) : f i < g := by have := G _ (h i).2; omega
    have all (x : Nat) (hx : x < g) : ∃ i, f i = x := by
      apply Classical.byContradiction; intro bad
      have lt : ((List.range g).erase x).length < g := by
        rw [List.length_erase_of_mem (List.mem_range.mpr hx),List.length_range]
        omega
      have u : g ≤ ((List.range g).erase x).length := by
        apply pigeon f inj
        intro i
        exact (List.mem_erase_of_ne (show f i ≠ x from fun e => bad ⟨i,e⟩)).mpr
          (List.mem_range.mpr (small i))
      omega
    apply count_all
    intro x hx
    by_cases left : x < g
    · obtain ⟨i,rfl⟩ := all x left
      exact (h i).1
    obtain ⟨i,e⟩ := all (x-n) (by omega)
    rw [show x = f i+n by omega]
    exact (h i).2

#print axioms short_nominal
end Ruler
