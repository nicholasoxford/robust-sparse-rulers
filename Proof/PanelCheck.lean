module
public import Plane
@[expose] public section
namespace Ruler.Square

def pt (i : Nat) : Point := (i/30,i%30)

def sites (s : Nat) := ((List.range 900).filter s.testBit).map pt

theorem uniq (s : Nat) : (sites s).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (List.Pairwise.filter s.testBit (List.nodup_range (n:=900)))
  intro a b ne eq
  simp only [pt,Prod.mk.injEq] at eq
  omega

theorem gridlim (s : Nat) (z : Point) (hz : z ∈ sites s) : z.1 < 30 ∧ z.2 < 30 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have g := List.mem_range.mp (List.mem_filter.mp hx).1
  simp only [pt]; omega

private theorem mem {s i : Nat} (h : i < 900) (p : s.testBit i) : pt i ∈ sites s :=
  List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr h,p⟩,rfl⟩

/-- Bits 0..9 of a record give the start, bits 10..19 give the end.
    The vertical displacement is biased by 27. -/
def check (s d e : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, t, seen =>
    let i := t%1024
    let j := t/1024%1024
    decide (i < 900 ∧ j < 900 ∧ i ≠ j ∧ j/30 = i/30+d ∧ j%30+27 = i%30+e) &&
    s.testBit i && s.testBit j && !seen.testBit i && !seen.testBit j &&
    check s d e k (t/1048576) (seen ||| 2^i ||| 2^j)

private theorem found {s d e : Nat} (k t seen : Nat) (ok : check s d e k t seen)
    (F : List Point) (short : F.length < k) :
    ∃ i j, pt i ∈ sites s ∧ pt j ∈ sites s ∧
      shift (pt i) (pt j) d ((e:Int)-27) ∧ seen.testBit i = false ∧
      seen.testBit j = false ∧ pt i ∉ F ∧ pt j ∉ F := by
  induction k generalizing F t seen with
  | zero => omega
  | succ k ih =>
    let i := t%1024
    let j := t/1024%1024
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨⟨a,b,_,hx,hy⟩,u⟩,v⟩,r⟩,l⟩,next⟩ := ok
    by_cases hit : pt i ∈ F ∨ pt j ∈ F
    · obtain ⟨z,hz,alt⟩ : ∃ z ∈ F, z = pt i ∨ z = pt j := by
        rcases hit with left|right
        · exact ⟨_,left,Or.inl rfl⟩
        · exact ⟨_,right,Or.inr rfl⟩
      have less : (F.erase z).length < k := by
        rw [List.length_erase_of_mem hz]
        have hp := List.length_pos_iff.mpr (show F ≠ [] by intro e; simp [e] at hz)
        omega
      obtain ⟨x,y,xs,ys,h,sx,sy,fx,fy⟩ := ih _ _ next _ less
      have fresh (w : Nat) (hw : (seen ||| 2^i ||| 2^j).testBit w = false)
          (avoid : pt w ∉ F.erase z) : seen.testBit w = false ∧ pt w ∉ F := by
        simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,
          decide_eq_false_iff_not] at hw
        have diff : pt w ≠ z := by
          intro eq
          rcases alt with rfl|rfl <;> simp only [pt,Prod.mk.injEq] at eq <;> omega
        exact ⟨hw.1.1,fun m => avoid ((List.mem_erase_of_ne diff).mpr m)⟩
      obtain ⟨sx',fx'⟩ := fresh x sx fx
      obtain ⟨sy',fy'⟩ := fresh y sy fy
      exact ⟨x,y,xs,ys,h,sx',sy',fx',fy'⟩
    · refine ⟨i,j,mem a u,mem b v,?_,r,l,fun h => hit (Or.inl h),fun h => hit (Or.inr h)⟩
      simp only [shift,pt,i,j]; omega

def valid (s : Nat) (n : Nat) (table : List Nat) : Bool :=
  (List.range (n+1)).all fun d => (List.range 55).all fun e =>
    (d == 0 && e == 27) || decide (e+n < 27 ∨ 27+n < e) || check s d e 9 ((table.getD d 0) >>> (180*e)) 0

theorem sound {s n : Nat} {table : List Nat} (lim : n ≤ 27) (good : valid s n table) :
    RectRobust (· ∈ sites s) 9 n n := by
  intro F short
  have pos (d e : Int) (l : 0 ≤ d) (hd : d.natAbs ≤ n) (he : e.natAbs ≤ n)
      (nz : d ≠ 0 ∨ e ≠ 0) :
      ∃ u v, u ∈ sites s ∧ v ∈ sites s ∧ shift u v d e ∧ u ∉ F ∧ v ∉ F := by
    have row := List.all_eq_true.mp good d.toNat (List.mem_range.mpr (by omega))
    have chk := List.all_eq_true.mp row (e+27).toNat (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at chk
    rcases chk with bad|ok
    · omega
    obtain ⟨x,y,xs,ys,h,_,_,fx,fy⟩ := found _ _ _ ok F short
    exact ⟨_,_,xs,ys,by unfold shift at *; omega,fx,fy⟩
  intro d e hd he nz
  by_cases p : 0 ≤ d
  · exact pos d e p hd he nz
  obtain ⟨u,v,xs,ys,h,fx,fy⟩ := pos (-d) (-e) (by omega) (by omega) (by omega) (by omega)
  exact ⟨_,_,ys,xs,by unfold shift at *; omega,fy,fx⟩
def fits (s : Nat) (W : Nat) : Bool :=
  (sites s).all fun u => decide (u.1 < W ∧ u.2 < W)
theorem fits_ok {s W} (h : fits s W = true) (u : Point) (hu : u ∈ sites s) :
    u.1 < W ∧ u.2 < W := of_decide_eq_true (List.all_eq_true.mp h u hu)
end Ruler.Square
