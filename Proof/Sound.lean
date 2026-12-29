module
public import Kernel
@[expose] public section
namespace Factor

/-- The list t accounts for up to r further sites. The invariant is
    deliberately one-sided. No accepted certificate may exclude a solution
    even when lo, hi or t contain extra sites, or a split is repeated. -/
def Closed (n lo hi r : Nat) : Prop :=
  ∀ s t : List Nat, t.length ≤ r →
    (∀ x ∈ s, lo.testBit x = true ∨ (x ∈ t ∧ hi.testBit x = true)) →
    ¬ Triple s n

theorem keep {m i x : Nat} (h : m.testBit x = true) (hne : x ≠ i) :
    (clear m i).testBit x = true := by
  simp [clear, Nat.testBit_xor, Nat.testBit_and, h, Ne.symm hne]

theorem fork (n lo hi r i : Nat) (no : Closed n lo (clear hi i) r)
    (yes : Closed n (lo ||| 2^i) hi (r-1)) : Closed n lo hi r := by
  intro s t ht sub
  by_cases h : i ∈ t
  · apply yes s (t.erase i) (by rw [List.length_erase_of_mem h]; omega)
    intro x hx
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases e : x = i
    · simp [e]
    rcases sub x hx with h1 | ⟨h2,h3⟩
    · simp [h1]
    · exact Or.inr ⟨(List.mem_erase_of_ne e).mpr h2,h3⟩
  · apply no s t ht
    intro x hx
    rcases sub x hx with h1 | ⟨h2,h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2,keep h3 (by rintro rfl; contradiction)⟩

theorem leaf_sound {n m d a b : Nat} (h : leaf n m d a b = true)
    (s : List Nat) (sub : ∀ x ∈ s, m.testBit x = true) : ¬ Triple s n := by
  simp only [leaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hd,hd'⟩,zero⟩ := h
  intro sol
  obtain ⟨x,hx,hy,u,v⟩ := sol d hd hd' a b
  have h1 := keep (keep (sub x hx) u) v
  have h2 := sub _ hy
  have bad := congrArg (fun z : Nat => z.testBit x) zero
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, h1, h2, Nat.zero_testBit] at bad
  contradiction

theorem sound {n f lo hi r c : Nat} (h : check n f lo hi r c = true) :
    Closed n lo hi r := by
  induction f generalizing lo hi r c with
  | zero => simp [check] at h
  | succ f ih =>
    rw [check] at h
    dsimp only at h
    split at h
    · intro s t ht sub
      apply leaf_sound h s
      intro x hx
      split
      next e =>
        have z : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        simpa [z] using sub x hx
      next =>
        rw [Nat.testBit_or, Bool.or_eq_true]
        exact (sub x hx).imp_right And.right
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact fork n lo hi r (c%32) (ih a) (ih b)
end Factor
