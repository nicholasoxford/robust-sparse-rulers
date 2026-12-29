import Nominal
namespace Ruler

/-- Two coordinate positions. Both components of the displacement may have
    either sign, and one may be zero. -/
abbrev Point := Nat × Nat

def grid (A B : Sites) (z : Point) : Prop := A z.1 ∧ B z.2

def shift (u v : Point) (d e : Int) : Prop :=
  (v.1 : Int) = (u.1 : Int)+d ∧ (v.2 : Int) = (u.2 : Int)+e

def RectSafe (T : Point → Prop) (k a b : Nat) : Prop :=
  ∀ d e : Int, d.natAbs ≤ a → e.natAbs ≤ b → (d ≠ 0 ∨ e ≠ 0) →
    ∃ p q : Fin k → Point,
      (∀ i, T (p i) ∧ T (q i) ∧ shift (p i) (q i) d e) ∧
      (∀ i j, p i = p j → i = j) ∧ (∀ i j, q i = q j → i = j) ∧
      ∀ i j, p i ≠ q j

def RectRobust (T : Point → Prop) (k a b : Nat) : Prop :=
  ∀ F : List Point, F.length < k → ∀ d e : Int,
    d.natAbs ≤ a → e.natAbs ≤ b → (d ≠ 0 ∨ e ≠ 0) →
    ∃ u v, T u ∧ T v ∧ shift u v d e ∧ u ∉ F ∧ v ∉ F

/-- A lag of zero needs distinct loops. A negative lag reverses the edges. -/
private theorem signed_axis {S : Sites} {k a : Nat} (A : Safe S k a)
    (pa : 0 < a) (d : Int) (hd : d.natAbs ≤ a) :
    ∃ p q : Fin k → Nat,
      (∀ i, S (p i) ∧ S (q i) ∧ (q i : Int) = (p i : Int)+d) ∧
      (∀ i j, p i = p j → i = j) ∧ (∀ i j, q i = q j → i = j) ∧
      (d ≠ 0 → ∀ i j, p i ≠ q j) := by
  by_cases zero : d = 0
  · obtain ⟨x,⟨hx,inj⟩,_⟩ := A 1 (by decide) pa
    exact ⟨x,x,fun i => ⟨(hx i).1,(hx i).1,by omega⟩,inj,inj,fun h => (h zero).elim⟩
  obtain ⟨x,⟨hx,inj⟩,sep⟩ := A d.natAbs (by omega) hd
  have plus (i j) (h : x i + d.natAbs = x j + d.natAbs) : i = j :=
    inj i j (Nat.add_right_cancel h)
  by_cases pos : 0 < d
  · exact ⟨x,fun i => x i + d.natAbs,fun i => ⟨(hx i).1,(hx i).2,by dsimp only; omega⟩,
       inj,plus,fun _ => sep⟩
  · exact ⟨fun i => x i + d.natAbs,x,fun i => ⟨(hx i).2,(hx i).1,by dsimp only; omega⟩,
       plus,inj,fun _ i j => (sep j i).symm⟩

/-- The Cartesian product of two axis matchings has the product number of
    disjoint edges. No interpretation as independent row failures is needed. -/
theorem plane {A B : Sites} {g h a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (left : Safe A g a) (right : Safe B h b) :
    RectSafe (grid A B) (g*h) a b := by
  intro d e hd he nz
  obtain ⟨u,v,p,p1,p2,p3⟩ := signed_axis left ha d hd
  obtain ⟨w,z,q,q1,q2,q3⟩ := signed_axis right hb e he
  have ph (i : Fin (g*h)) : 0 < h := by
    apply Nat.pos_of_ne_zero
    intro h0
    have := i.isLt
    have : g*h = 0 := by rw [h0,Nat.mul_zero]
    omega
  let I (i : Fin (g*h)) : Fin g := ⟨i.val/h,(Nat.div_lt_iff_lt_mul (ph i)).mpr i.isLt⟩
  let J (i : Fin (g*h)) : Fin h := ⟨i.val%h,Nat.mod_lt _ (ph i)⟩
  have reconstruct (i : Fin (g*h)) : h*(I i).val + (J i).val = i.val := Nat.div_add_mod _ _
  have unique (i j) (l : I i = I j) (r : J i = J j) : i = j := by
    apply Fin.ext
    rw [← reconstruct i, ← reconstruct j, l, r]
  refine ⟨fun i => (u (I i), w (J i)), fun i => (v (I i), z (J i)), ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨l,r,s⟩ := p (I i)
    obtain ⟨m,t,k⟩ := q (J i)
    exact ⟨⟨l,m⟩,⟨r,t⟩,s,k⟩
  · intro i j eq
    exact unique _ _ (p1 _ _ (congrArg Prod.fst eq)) (q1 _ _ (congrArg Prod.snd eq))
  · intro i j eq
    exact unique _ _ (p2 _ _ (congrArg Prod.fst eq)) (q2 _ _ (congrArg Prod.snd eq))
  · intro i j eq
    rcases nz with m|m
    · exact p3 m (I i) (I j) (congrArg Prod.fst eq)
    · exact q3 m (J i) (J j) (congrArg Prod.snd eq)

/-- A list hitting k disjoint pairs has at least k entries. -/
private theorem pair_hits {α : Type} [DecidableEq α] {k : Nat} (p q : Fin k → α)
    (pi : ∀ i j, p i = p j → i = j) (qi : ∀ i j, q i = q j → i = j)
    (sep : ∀ i j, p i ≠ q j)
    (F : List α) (hit : ∀ i, p i ∈ F ∨ q i ∈ F) : k ≤ F.length := by
  induction k generalizing F with
  | zero => omega
  | succ k ih =>
    let u : Fin (k+1) := ⟨k,by omega⟩
    let w (i : Fin k) : Fin (k+1) := ⟨i.val,by omega⟩
    have ne (i : Fin k) : w i ≠ u := by
      intro eq
      have h : i.val = k := congrArg (@Fin.val _) eq
      omega
    have winj (i j) (e : w i = w j) : i = j := Fin.ext (congrArg (@Fin.val (k+1)) e)
    obtain ⟨y,mem,e⟩ : ∃ y ∈ F, y = p u ∨ y = q u := by
      rcases hit u with a|a
      · exact ⟨_,a,Or.inl rfl⟩
      · exact ⟨_,a,Or.inr rfl⟩
    have sub (i : Fin k) : p (w i) ∈ F.erase y ∨ q (w i) ∈ F.erase y := by
      have py : p (w i) ≠ y := by
        rcases e with rfl|rfl
        · exact fun eq => ne i (pi _ _ eq)
        · exact sep _ _
      have qy : q (w i) ≠ y := by
        rcases e with rfl|rfl
        · exact (sep _ _).symm
        · exact fun eq => ne i (qi _ _ eq)
      rw [List.mem_erase_of_ne py,List.mem_erase_of_ne qy]
      exact hit _
    have bound := ih (fun i => p (w i)) (fun i => q (w i))
      (fun i j eq => winj i j (pi _ _ eq)) (fun i j eq => winj i j (qi _ _ eq))
      (fun i j => sep (w i) (w j)) (F.erase y) sub
    have hp := List.length_pos_iff.mpr (show F ≠ [] by intro h; simp [h] at mem)
    rw [List.length_erase_of_mem mem] at bound
    omega

theorem plane_survives {T k a b} (C : RectSafe T k a b) : RectRobust T k a b := by
  intro F l d e hd he ne
  obtain ⟨p,q,sites,pi,qi,sep⟩ := C d e hd he ne
  apply Classical.byContradiction
  intro bad
  apply Nat.not_le.mpr l
  apply pair_hits p q pi qi sep F
  intro i
  by_cases h : p i ∈ F
  · exact Or.inl h
  · exact Or.inr (Classical.byContradiction fun m =>
      bad ⟨p i,q i,(sites i).1,(sites i).2.1,(sites i).2.2,h,m⟩)

def cart (U V : List Nat) : List Point := U.flatMap fun x => V.map fun y => (x,y)

theorem cart_mem {U V : List Nat} {p : Point} :
    p ∈ cart U V ↔ grid (· ∈ U) (· ∈ V) p := by
  rcases p with ⟨x,y⟩
  simp [cart, List.mem_flatMap, List.mem_map, grid, Prod.mk.injEq]

theorem cart_len (U V : List Nat) : (cart U V).length = U.length * V.length := by
  induction U with
  | nil => simp [cart]
  | cons x xs ih =>
    unfold cart at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,
      Nat.succ_mul,Nat.add_comm]

theorem cart_nodup {U V : List Nat} (u : U.Nodup) (v : V.Nodup) : (cart U V).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) v
  · apply List.Pairwise.imp _ u
    intro a b ne x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

/-- At the positive corner, all possible starts lie in a g by h box,
    regardless of the chosen layout inside the footprint. -/
theorem corner_bound {T : Point → Prop} {k a b g h : Nat}
    (grid_lim : ∀ u, T u → u.1 < a+g ∧ u.2 < b+h)
    (pos : 0 < a ∨ 0 < b) (C : RectRobust T k a b) : k ≤ g*h := by
  apply Nat.le_of_not_lt
  intro small
  let F := cart (List.range g) (List.range h)
  have lt : F.length < k := by simpa only [F,cart_len,List.length_range] using small
  obtain ⟨u,v,_,hv,⟨s,t⟩,absent,_⟩ := C F lt a b (by omega) (by omega) (by omega)
  obtain ⟨x,y⟩ := grid_lim v hv
  apply absent
  exact cart_mem.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩

def axisC : List Nat := [0,1,2,3,4,5,8,12,13,17,21,22,26,27,28]

/-- Three starts at each displacement from 1 through 26. -/
private def cert : List (List Nat) :=
  [[0,2,4],[0,1,26],[0,1,2],[0,1,8],[0,3,12],
   [2,21,22],[1,5,21],[0,4,5],[3,4,8],[2,3,17],
   [1,2,17],[0,1,5],[0,4,8],[3,8,12],[2,12,13],
   [1,5,12],[0,4,5],[3,4,8],[2,3,8],[1,2,8],
   [0,1,5],[0,4,5],[3,4,5],[2,3,4],[1,2,3],[0,1,2]]

private def witness (r : Fin 26) (i : Fin 3) : Nat :=
  (cert.getD r.val []).getD i.val 0

set_option maxHeartbeats 2000000 in
private theorem cert_ok :
    ∀ r : Fin 26,
      (∀ i, witness r i ∈ axisC ∧ witness r i + (r.val+1) ∈ axisC) ∧
      (∀ i j, witness r i = witness r j → i = j) ∧
      (∀ i j, witness r i ≠ witness r j + (r.val+1)) := by decide +kernel

theorem axis_safe : Safe (· ∈ axisC) 3 26 := by
  intro d p q
  let r : Fin 26 := ⟨d-1,by omega⟩
  have h : d = r.val+1 := by dsimp [r]; omega
  rw [h]
  obtain ⟨e,i,s⟩ := cert_ok r
  exact ⟨witness r,⟨e,i⟩,s⟩

def panel : List Point := cart axisC axisC

theorem panel_safe : RectSafe (· ∈ panel) 9 26 26 := by
  simp only [panel,cart_mem]
  exact plane (by decide) (by decide) axis_safe axis_safe

theorem panel_exact : panel.Nodup ∧ panel.length = 225 ∧
    (∀ u ∈ panel, u.1 < 29 ∧ u.2 < 29) ∧
    RectRobust (· ∈ panel) 9 26 26 ∧ ¬ RectRobust (· ∈ panel) 10 26 26 := by
  have nd : axisC.Nodup := by decide +kernel
  have bound : ∀ i ∈ axisC, i < 29 := by simp [axisC]
  have fit (u : Point) (hu : u ∈ panel) : u.1 < 29 ∧ u.2 < 29 := by
    obtain ⟨x,y⟩ := cart_mem.mp hu
    exact ⟨bound _ x,bound _ y⟩
  refine ⟨cart_nodup nd nd, by rw [panel,cart_len]; decide,fit,plane_survives panel_safe,?_⟩
  intro h
  have := corner_bound (g:=3) (h:=3) (a:=26) (b:=26) fit (by decide) h
  omega

#print axioms plane
#print axioms plane_survives
#print axioms corner_bound
#print axioms panel_exact
end Ruler
