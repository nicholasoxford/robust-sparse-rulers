module
public import Lower
@[expose] public section
namespace Ruler

/-- The first run has length a. The second and third have length g. -/
def Three (a b g x : Nat) : Prop :=
  x < a ∨ (b ≤ x ∧ x < b+g) ∨ (b+a ≤ x ∧ x < b+a+g)

private def gap (d j : Nat) := d*(j/d*2)+j%d
private theorem local_edges {d g : Nat} (_p : 0 < d) (h : 2*d ≤ g) (j : Nat)
    (le : 3*j < g) : gap d j + d < g := by
  have e := Nat.div_add_mod j d
  unfold gap
  rw [← Nat.mul_assoc]
  by_cases r : j < d
  · rw [Nat.div_eq_of_lt r, Nat.mul_zero, Nat.mod_eq_of_lt r]; omega
  omega

private theorem local_inj {d i j : Nat} (p : 0 < d)
    (e : gap d i = gap d j) : i = j := by
  have eq := digit_unique (Nat.mod_lt i p) (Nat.mod_lt j p) e
  have q : i/d = j/d := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) eq.1
  have h := Nat.div_add_mod i d
  rw [q,eq.2,Nat.div_add_mod] at h
  exact h.symm

private theorem local_sep {d i j : Nat} (p : 0 < d)
    (e : gap d i = gap d j + d) : False := by
  have h : gap d j + d = d*(j/d*2+1)+j%d := by
    unfold gap; rw [Nat.mul_add,Nat.mul_one]; omega
  have e' : i/d*2 = j/d*2+1 :=
    (digit_unique (Nat.mod_lt i p) (Nat.mod_lt j p) (e.trans h)).1
  omega

private def start (a b i : Nat) := if i%3=0 then 0 else if i%3=1 then b else b+a

private theorem small_edges {a b g d : Nat} (ga : g ≤ a) (ab : a ≤ b)
    (p : 0 < d) (h : 2*d ≤ g) :
    ∃ f : Fin g → Nat, Pairs (Three a b g) d f ∧ ∀ i j, f i ≠ f j + d := by
  have room (i : Fin g) : gap d (i.val/3)+d < g := local_edges p h _ (by omega)
  have same (i j : Fin g) (l : Nat) (ll : l ≤ d)
      (e : start a b i.val + gap d (i.val/3) =
           start a b j.val + gap d (j.val/3)+l) :
      i.val%3=j.val%3 ∧ gap d (i.val/3) = gap d (j.val/3)+l := by
    have ri := room i
    have rj := room j
    unfold start at e
    split at e <;> split at e <;> (try split at e) <;> (try split at e) <;> omega
  refine ⟨fun i => start a b i.val + gap d (i.val/3),⟨?_,?_⟩,?_⟩
  · intro i
    have := room i
    simp only [Three,start]; split <;> (try split) <;> omega
  · intro i j e
    obtain ⟨r,w⟩ := same i j 0 (by omega) e
    have := local_inj p w
    apply Fin.ext; omega
  · intro i j e
    exact local_sep p (same i j d (by omega) e).2

set_option maxHeartbeats 1500000 in
theorem construct {g a b : Nat} (ga : g ≤ a) (ab : a ≤ b)
    (fit : b+g ≤ 2*a+1) : Safe (Three a b g) g (b+a) := by
  intro d p bound
  by_cases small : 2*d ≤ g
  · exact small_edges ga ab p small
  by_cases first : 2*d ≤ a
  · refine ⟨fun i => if i.val < d then i.val else b+(i.val-d),⟨?_,?_⟩,?_⟩
    · intro i; simp only [Three]; split <;> omega
    · intro i j h; dsimp only at h; apply Fin.ext; split at h <;> split at h <;> omega
    · intro i j; dsimp only; split <;> split <;> omega
  by_cases low : d ≤ a
  · refine ⟨fun i => if i.val < a-d then i.val else b+i.val,⟨?_,?_⟩,?_⟩
    · intro i; simp only [Three]; split <;> omega
    · intro i j h; dsimp only at h; apply Fin.ext; split at h <;> split at h <;> omega
    · intro i j; dsimp only; split <;> split <;> omega
  by_cases middle : d ≤ b
  · refine ⟨fun i => b+i.val-d,⟨?_,?_⟩,?_⟩
    · intro i; simp only [Three]; omega
    · intro i j h; dsimp only at h; apply Fin.ext; omega
    · intro i j; dsimp only; omega
  by_cases high : b+g ≤ d
  · refine ⟨fun i => b+a+i.val-d,⟨?_,?_⟩,?_⟩
    · intro i; simp only [Three]; omega
    · intro i j h; dsimp only at h; apply Fin.ext; omega
    · intro i j; dsimp only; omega
  refine ⟨fun i => if i.val+d < b+g then i.val else a-g+i.val,⟨?_,?_⟩,?_⟩
  · intro i; simp only [Three]; split <;> omega
  · intro i j h; dsimp only at h; apply Fin.ext; split at h <;> split at h <;> omega
  · intro i j; dsimp only; split <;> split <;> omega

def layout (a b g : Nat) := List.range a ++ List.range' b g ++ List.range' (b+a) g

theorem membership {x a b g : Nat} : x ∈ layout a b g ↔ Three a b g x := by
  simp only [layout,List.mem_append,List.mem_range,List.mem_range',Three,Nat.one_mul]
  constructor
  · rintro ((e|⟨i,l,h⟩)|⟨i,l,h⟩) <;> omega
  · rintro (e|e|e)
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr ⟨x-b,by omega,by omega⟩)
    · exact Or.inr ⟨x-(b+a),by omega,by omega⟩

/-- Exact least length for the deletion problem. Duplicates are allowed in
    the competing lists, which only strengthens the lower bound. -/
def Minimum (g n w : Nat) : Prop :=
  (∃ S : List Nat, S.length = w ∧ (∀ x ∈ S, x < n+g) ∧ Robust (· ∈ S) g n) ∧
    ∀ S : List Nat, (∀ x ∈ S, x < n+g) → Robust (· ∈ S) g n → w ≤ S.length

theorem dense {g n : Nat} (pos : 0 < g) (lo : 2*g ≤ n) (hi : n ≤ 5*g+1) :
    Minimum g n (3*g+(n-2*g+1)/3) := by
  let t := (n-2*g+1)/3
  let a := g+t
  let b := n-a
  have ga : g ≤ a := by omega
  have ab : a ≤ b := by omega
  have fit : b+g ≤ 2*a+1 := by omega
  have eq : b+a = n := by omega
  constructor
  · refine ⟨layout a b g, ?_, ?_, ?_⟩
    · simp only [layout,List.length_append,List.length_range',List.length_range]; omega
    · intro x hx; have := membership.mp hx; unfold Three at this; omega
    · intro F hF d p q
      obtain ⟨x,hx,hy,u,v⟩ := survives (construct ga ab fit) F hF d p (by omega)
      exact ⟨x,membership.mpr hx,membership.mpr hy,u,v⟩
  · intro S bd R
    exact lower S bd R pos lo (by omega) (by omega)
end Ruler
