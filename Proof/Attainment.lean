module
public import Kernel

@[expose] public section
namespace Factor

abbrev Row := Nat × Nat × Nat

def rowOK (s : List Nat) (d : Nat) (row : Row) : Bool :=
  let (x,y,z) := row
  [x,d+x,y,d+y,z,d+z].all (· ∈ s) && decide [x,y,z].Nodup

def rowsOK (s : List Nat) (n : Nat) (rows : List Row) : Bool :=
  (List.range n).all fun i => (rows[i]?).any (rowOK s (i+1))

theorem row_exists {s n rows} (h : rowsOK s n rows = true)
    {d : Nat} (p : 0 < d) (q : d ≤ n) : ∃ row, rowOK s d row = true := by
  have e := List.all_eq_true.mp h (d-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel p] at e
  cases hx : rows[d-1]? with
  | none => simp [hx] at e
  | some r => exact ⟨r,by simpa [hx] using e⟩

theorem rows_triple {s n rows} (h : rowsOK s n rows = true) : Triple s n := by
  intro d p q a b
  obtain ⟨⟨x,y,z⟩,ok⟩ := row_exists h p q
  simp [rowOK, List.nodup_cons] at ok
  obtain ⟨⟨u,v,w,t,i,j⟩,e⟩ := ok
  by_cases hx : x ≠ a ∧ x ≠ b
  · exact ⟨x,u,v,hx⟩
  by_cases hy : y ≠ a ∧ y ≠ b
  · exact ⟨y,w,t,hy⟩
  exact ⟨z,i,j,by omega⟩

def Fits (s : List Nat) (n : Nat) := ∀ x ∈ s, x < n+3

def Attains (s : List Nat) (n : Nat) :=
  Fits s n ∧ s.Nodup ∧ s.length = 15 ∧ Triple s n

/-- Patwari et al., arXiv:2509.07442v2, Section V.A. -/
def A : List Nat := [0, 1, 2, 6, 7, 8, 15, 16, 17, 24, 25, 26, 27, 28, 29]
def rowsA : List Row := [
  (0,6,15), (0,6,15), (24,25,26), (2,24,25), (1,2,24),
  (0,1,2), (0,1,17), (0,7,16), (6,7,8), (6,7,15),
  (6,15,16), (15,16,17), (2,15,16), (1,2,15), (0,1,2),
  (0,1,8), (0,7,8), (6,7,8), (6,7,8), (6,7,8),
  (6,7,8), (2,6,7), (1,2,6), (0,1,2), (0,1,2),
  (0,1,2), (0,1,2)]

theorem witness27 : Attains A 27 := by
  refine ⟨?_,by decide,by decide,rows_triple (rows := rowsA) (by decide +kernel)⟩
  simp [Fits,A]

def C : List Nat := [0, 1, 2, 3, 4, 5, 8, 12, 13, 17, 21, 22, 26, 27, 28]
def rowsC : List Row := [
  (0,2,4), (0,1,26), (0,1,2), (0,1,8), (0,3,12),
  (2,21,22), (1,5,21), (0,4,5), (3,4,8), (2,3,17),
  (1,2,17), (0,1,5), (0,4,8), (3,8,12), (2,12,13),
  (1,5,12), (0,4,5), (3,4,8), (2,3,8), (1,2,8),
  (0,1,5), (0,4,5), (3,4,5), (2,3,4), (1,2,3),
  (0,1,2)]

theorem witness26 : Attains C 26 := by
  refine ⟨?_,by decide,by decide,rows_triple (rows := rowsC) (by decide +kernel)⟩
  simp [Fits,C]

end Factor
