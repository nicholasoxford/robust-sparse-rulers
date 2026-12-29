module
public import Extend
@[expose] public section
namespace Ruler

/-- Arbitrary lists of fewer than g failures may include unoccupied sites. -/
def Robust (S : Sites) (g n : Nat) : Prop :=
  ∀ F : List Nat, F.length < g → ∀ d, 0 < d → d ≤ n →
    ∃ x, S x ∧ S (x+d) ∧ x ∉ F ∧ x+d ∉ F

private theorem cost {S g n} (R : Robust S g n) (F : List Nat) (d : Nat)
    (p : 0 < d) (q : d ≤ n)
    (all : ∀ x, S x → S (x+d) → x ∈ F ∨ x+d ∈ F) : g ≤ F.length := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨x,hx,hy,f1,f2⟩ := R F bad d p q
  exact (all x hx hy).elim f1 f2

def ring (g n t x : Nat) : Bool :=
  decide (g ≤ x ∧ x < n ∧ (x < g+t ∨ n ≤ x+t))
def core (g n t x : Nat) : Bool := decide (g+t ≤ x ∧ x+t < n)

private theorem demand (S : List Nat) {g n} (G : ∀ x ∈ S, x < n+g)
    (R : Robust (· ∈ S) g n) (hg : 0 < g) (hn : 2*g ≤ n)
    (t : Nat) (ht : t ≤ g) : t ≤ (S.filter (ring g n t)).length := by
  let F := S.filter (ring g n t) ++ List.range' t (g-t)
  have h : g ≤ F.length := by
    apply cost R F (n-t) (by omega) (by omega)
    intro x hx hy
    have bd := G _ hy
    by_cases b : x < t
    · right; apply List.mem_append.mpr; left
      exact List.mem_filter.mpr ⟨hy,by simp only [ring,decide_eq_true_eq]; omega⟩
    left; apply List.mem_append.mpr
    by_cases c : x < g
    · right; exact List.mem_range'.mpr ⟨x-t,by omega,by omega⟩
    left; exact List.mem_filter.mpr ⟨hx,by simp only [ring,decide_eq_true_eq]; omega⟩
  simp only [F,List.length_append,List.length_range'] at h
  omega

private theorem bonus (S : List Nat) (p q : Nat → Bool)
    (sub : ∀ z, p z = true → q z = true)
    (x y : Nat) (ne : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    (px : p x = false) (py : p y = false) (qx : q x = true) (qy : q y = true) :
    (S.filter p).length + 2 ≤ (S.filter q).length := by
  have H (L : List Nat) :
      (L.filter p).length + (if x ∈ L then 1 else 0) + (if y ∈ L then 1 else 0)
      ≤ (L.filter q).length := by
    induction L with
    | nil => simp
    | cons z l ih =>
      by_cases a : x = z
      · subst z
        simp only [List.filter_cons,px,qx,List.mem_cons,ne.symm, ↓reduceIte,
          Bool.false_eq_true, true_or, false_or, List.length_cons]
        omega
      by_cases b : y = z
      · subst z
        simp only [List.filter_cons,py,qy,List.mem_cons,ne, ↓reduceIte,
          Bool.false_eq_true, true_or, false_or, List.length_cons]
        omega
      simp only [List.filter_cons,List.mem_cons,a,b,false_or]
      cases hp : p z with
      | true => simp only [sub _ hp,↓reduceIte,List.length_cons]; omega
      | false => cases hq : q z <;> simp only [Bool.false_eq_true, ↓reduceIte,List.length_cons] <;> omega
  simpa [hx,hy,Nat.add_assoc] using H S

private theorem total (S : List Nat) (g n t : Nat) (hn : 2*g ≤ n) :
    (S.filter (· < g)).length + (S.filter (· ≥ n)).length +
    ((S.filter (ring g n t)).length + (S.filter (core g n t)).length) ≤ S.length := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons,List.length_cons,ring,core,decide_eq_true_eq] at *
    split <;> split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- The lower bound works even for a list with repeated sites. -/
theorem lower (S : List Nat) {g n t : Nat} (G : ∀ x ∈ S, x < n+g)
    (R : Robust (· ∈ S) g n) (hg : 0 < g) (hn : 2*g ≤ n)
    (ht : t ≤ g) (lo : 2*g+3*t ≤ n+1) :
    3*g+t ≤ S.length := by
  have left : g ≤ (S.filter (· < g)).length := by
    apply cost R _ n (by omega) (by omega)
    intro x hx hy
    have := G _ hy
    exact Or.inl (List.mem_filter.mpr ⟨hx,by simp; omega⟩)
  have right : g ≤ (S.filter (· ≥ n)).length := by
    apply cost R _ n (by omega) (by omega)
    intro x hx hy
    exact Or.inr (List.mem_filter.mpr ⟨hy,by simp⟩)
  have sum := total S g n t hn
  have need := demand S G R hg hn t ht
  let F := S.filter (core g n t)
  by_cases small : F.length < g
  · obtain ⟨x,hx,hy,a,b⟩ := R F small (g+t) (by omega) (by omega)
    have bd := G _ hy
    have out1 : core g n t x ≠ true := fun c => a (List.mem_filter.mpr ⟨hx,c⟩)
    have out2 : core g n t (x+(g+t)) ≠ true := fun c => b (List.mem_filter.mpr ⟨hy,c⟩)
    simp only [ne_eq,core,decide_eq_true_eq] at out1 out2
    have pos : t > 0 := by omega
    have fewer := demand S G R hg hn (t-1) (by omega)
    have more := bonus S (ring g n (t-1)) (ring g n t)
      (by simp only [ring,decide_eq_true_eq]; intro z; omega)
      x (x+(g+t)) (by omega) hx hy
      (by simp [ring]; omega) (by simp [ring]; omega)
      (by simp [ring]; omega) (by simp [ring]; omega)
    have plus : g ≤ (F ++ [x]).length := by
      apply cost R _ (g+t) (by omega) (by omega)
      intro z hz hw
      have hb := G _ hw
      simp only [F,List.mem_append,List.mem_filter,List.mem_singleton,core,decide_eq_true_eq]
      by_cases ex : z = x
      · exact Or.inl (Or.inr ex)
      by_cases ez : g+t ≤ z ∧ z+t < n
      · exact Or.inl (Or.inl ⟨hz,ez⟩)
      exact Or.inr (Or.inl ⟨hw,by omega⟩)
    simp only [F,List.length_append,List.length_cons,List.length_nil] at plus
    omega
  · unfold F at small
    omega
end Ruler
