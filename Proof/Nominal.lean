module
public import Dense
@[expose] public section
namespace Ruler

theorem pigeon {k : Nat} (f : Fin k → Nat)
    (inj : ∀ i j, f i = f j → i = j)
    (F : List Nat) (h : ∀ i, f i ∈ F) : k ≤ F.length := by
  induction k generalizing F with
  | zero => omega
  | succ k ih =>
    let u : Fin (k+1) := ⟨k,by omega⟩
    let w : Fin k → Fin (k+1) := fun i => ⟨i.val,by omega⟩
    have ne (i : Fin k) : w i ≠ u := by
      intro e; have ee : i.val = k := congrArg (@Fin.val (k+1)) e; omega
    have winj (i j) (e : f (w i) = f (w j)) : i = j :=
      Fin.ext (congrArg (@Fin.val (k+1)) (inj _ _ e))
    have sub (i : Fin k) : f (w i) ∈ F.erase (f u) :=
      (List.mem_erase_of_ne (show f (w i) ≠ f u from fun e => ne i (inj _ _ e))).mpr (h _)
    have lo := ih (fun i => f (w i)) winj (F.erase (f u)) sub
    rw [List.length_erase_of_mem (h u)] at lo
    have nn : F ≠ [] := by intro he; have e := h u; simp [he] at e
    have hp := List.length_pos_iff.mpr nn
    omega

def seg (S : List Nat) (l r : Nat) := S.filter (fun x => decide (l ≤ x ∧ x < r))

private theorem split_seg (S : List Nat) {l r t : Nat} (h : l ≤ t) (h' : t ≤ r) :
    (seg S l t).length + (seg S t r).length = (seg S l r).length := by
  induction S with
  | nil => simp [seg]
  | cons x xs ih =>
    unfold seg at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem cap {S : List Nat} {g n : Nat} (C : Counts (· ∈ S) g n)
    (d : Nat) (hd : d ≤ n) (l r i j u v : Nat)
    (cases' : ∀ x ∈ S, x+d ∈ S →
      (l ≤ x ∧ x < r) ∨ (i ≤ x ∧ x < j) ∨ (u ≤ x+d ∧ x+d < v)) :
    g ≤ r-l + (seg S i j).length + (seg S u v).length := by
  obtain ⟨f,h,inj⟩ := C d hd
  let F := List.range' l (r-l) ++ seg S i j ++ (seg S u v).map (· - d)
  suffices g ≤ F.length by simpa [F,Nat.add_assoc] using this
  apply pigeon f inj F
  intro z
  rcases cases' (f z) (h z).1 (h z).2 with a|b|c
  · apply List.mem_append.mpr; left; apply List.mem_append.mpr; left
    exact List.mem_range'.mpr ⟨f z-l,by omega,by omega⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_filter.mpr ⟨(h z).1, decide_eq_true b⟩))))
  · apply List.mem_append.mpr; right
    exact List.mem_map.mpr ⟨f z+d,List.mem_filter.mpr ⟨(h z).2,decide_eq_true c⟩,by simp⟩

theorem nominal_lower (S : List Nat) {g n : Nat} (G : ∀ x ∈ S, x < n+g)
    (C : Counts (· ∈ S) g n) (lo : g ≤ n) (hi : n ≤ 3*g) :
    2*g+(n-g+1)/2 ≤ S.length := by
  obtain ⟨f,h,inj⟩ := C n (by omega)
  have L : g ≤ (seg S 0 g).length := by
    apply pigeon f inj
    intro i
    have := G _ (h i).2
    exact List.mem_filter.mpr ⟨(h i).1,by simp; omega⟩
  have R : g ≤ (seg S n (n+g)).length := by
    apply pigeon (fun i => f i+n)
    · intro i j e; exact inj _ _ (Nat.add_right_cancel e)
    · intro i
      have := G _ (h i).2
      exact List.mem_filter.mpr ⟨(h i).2,by simp; omega⟩
  have tot : (seg S 0 (n+g)).length ≤ S.length := List.length_filter_le _ _
  have t1 := split_seg S (l:=0) (r:=n+g) (t:=n) (by omega) (by omega)
  have t2 := split_seg S (l:=0) (r:=n) (t:=g) (by omega) lo
  let m := n-g
  by_cases s : m ≤ g
  · have := cap C g lo m g g n g n (by intro x _ hy; have := G _ hy; omega)
    omega
  have u := cap C m (by omega) 0 0 g (2*g) m n (by intro x _ hy; have := G _ hy; omega)
  have v := cap C (2*g) (by omega) (m-g) g g m (2*g) n (by intro x _ hy; have := G _ hy; omega)
  have s1 := split_seg S (l:=g) (r:=n) (t:=m) (by omega) (by omega)
  have s2 := split_seg S (l:=g) (r:=n) (t:=2*g) (by omega) (by omega)
  omega

def NominalMinimum (g n w : Nat) : Prop :=
  (∃ S : List Nat, S.length = w ∧ (∀ x ∈ S, x < n+g) ∧ Counts (· ∈ S) g n) ∧
    ∀ S : List Nat, (∀ x ∈ S, x < n+g) → Counts (· ∈ S) g n → w ≤ S.length

theorem nominal {g n : Nat} (lo : g ≤ n) (hi : n ≤ 3*g) :
    NominalMinimum g n (2*g+(n-g+1)/2) := by
  let l := g+(n-g+1)/2
  let S := List.range l ++ List.range' n g
  have mem (x : Nat) : x ∈ S ↔ x < l ∨ (n ≤ x ∧ x < n+g) := by
    simp only [S,List.mem_append,List.mem_range,List.mem_range',Nat.one_mul]
    constructor
    · rintro (a|⟨i,r,e⟩) <;> omega
    · rintro (a|a)
      · exact Or.inl a
      · exact Or.inr ⟨x-n,by omega,by omega⟩
  refine ⟨⟨S,by simp only [S,List.length_append,List.length_range,List.length_range']; omega,
    ?_,?_⟩,fun T G C => nominal_lower T G C lo hi⟩
  · intro x hx; have := (mem x).mp hx; omega
  intro d hd
  by_cases sl : d ≤ l
  · refine ⟨fun i => if i.val+d < l then i.val else n-l+i.val,?_,?_⟩
    · intro i; simp only [mem]; split <;> omega
    · intro i j e; dsimp only at e; apply Fin.ext; split at e <;> split at e <;> omega
  · refine ⟨fun i => n-d+i.val,?_,?_⟩
    · intro i; simp only [mem]; omega
    · intro i j e; dsimp only at e; apply Fin.ext; omega
end Ruler
