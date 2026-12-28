import Floor
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


/-- W is an integer scale. For k=1,2 use the same four digit
positions with prefixes 1,W,W²,W³ inside groups of size W⁴. -/
def side (W : Nat) := W^4
def bankSize (W : Nat) := 16*W^2
def remPart (k t : Nat) := if k=1 then 0 else t

structure Layout (n k W : Nat) where
  w : Word
  u : Word
  v : Word
  z : Word
  nd : w.Nodup
  mass : w.length+7=n
  sub : (u++(v++z)).Sublist w
  lu : u.length=side W
  lv : v.length=side W
  lz : z.length=remPart k (side W)
  order : k=1 ∨ k=2
  large : 8 ≤ W

namespace Layout
variable {n k W : Nat} (D : Layout n k W) (R : Relation)
def q := D.v++D.z
def pre (d : Nat) := D.v.take d ++ D.z.take d
def fix := D.u.take (4*bankSize W)

def Accept := Independent R D.fix ∧ Joined R D.u D.q ∧ Joined R D.v D.z

def val (j : Nat) := c R (D.pre (W^j)) k
def weight (j : Nat) := (D.val R j,bankSize W)
def scales := [D.weight R 3,D.weight R 2,D.weight R 1,D.weight R 0]

theorem subPre (d : Nat) : (D.pre d).Sublist D.q :=
  (List.take_sublist d D.v).append (List.take_sublist d D.z)

theorem subQ : D.q.Sublist D.w :=
  (List.sublist_append_right _ _).trans D.sub

theorem subU : D.u.Sublist D.w :=
  (List.sublist_append_left _ _).trans D.sub

theorem enough : 4*bankSize W ≤ D.u.length := by
  rw [D.lu]
  have sq := Nat.pow_le_pow_left D.large 2
  rw [show (8:Nat)^2=64 by decide] at sq
  unfold side bankSize
  rw [show W^4=W^2*W^2 by rw [← Nat.pow_add],← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ sq

theorem values (ok : D.Accept R) (j : Nat) (hj : j ≤ 3) :
    (W^j)^k ≤ D.val R j ∧ D.val R j ≤ 2*((W^j)^k) ∧ (j=0 → D.val R j=1) := by
  have hw := D.large
  have d : W^j ≤ side W := Nat.pow_le_pow_right (by omega) (by omega)
  have lv : (D.v.take (W^j)).length=W^j := by simp [D.lv,Nat.min_eq_left d]
  unfold val pre
  rcases D.order with h|h
  · have z : D.z=[] := List.eq_nil_of_length_eq_zero (by simp [D.lz,remPart,h])
    subst k
    rw [z,List.take_nil,List.append_nil,c1,lv,Nat.pow_one]
    exact ⟨by omega,by omega,fun e => by rw [e,Nat.pow_zero]⟩
  · have lz : (D.z.take (W^j)).length=W^j := by simp [D.lz,remPart,h,Nat.min_eq_left d]
    have jn : Joined R (D.v.take (W^j)) (D.z.take (W^j)) :=
      fun x hx y hy => ok.2.2 _ (List.take_subset _ _ hx) _ (List.take_subset _ _ hy)
    have l := GP.Rows.mixed jn (k:=1) (by decide)
    rw [c1,lv,lz,show 1+1=2 by rfl] at l
    have u := cap R (D.v.take (W^j)++D.z.take (W^j)) 2
    rw [List.length_append,lv,lz] at u
    have s := tri (W^j+W^j)
    rw [squared] at s
    subst k
    rw [Nat.pow_two]
    refine ⟨by omega,by omega,?_⟩
    intro zero
    subst j
    simp only [Nat.pow_zero,Nat.one_mul,show B (1+1) 2=1 by decide] at l u ⊢
    omega

theorem step (ok : D.Accept R) (j : Nat) (hj : j < 3) :
    D.val R (j+1) ≤ bankSize W * D.val R j := by
  have a := (D.values R ok (j+1) hj).2.1
  have b := (D.values R ok j (by omega)).1
  have hw := D.large
  have t : W^k ≤ W^2 := Nat.pow_le_pow_right (by omega) (by rcases D.order with h|h <;> omega)
  rw [Nat.pow_succ W j,Nat.mul_pow,Nat.mul_comm _ (W^k),← Nat.mul_assoc] at a
  exact Nat.le_trans a (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 2≤16) t) b)

theorem roomOK (ok : D.Accept R) : room (D.scales R) := by
  have a := D.step R ok 0 (by decide)
  have b := D.step R ok 1 (by decide)
  have c := D.step R ok 2 (by decide)
  have z := (D.values R ok 0 (by decide)).2.2 rfl
  change D.val R 1 ≤ _ at a
  change D.val R 2 ≤ _ at b
  change D.val R 3 ≤ _ at c
  simp only [scales,weight,room,width]
  refine ⟨by omega,by omega,by omega,by omega,True.intro⟩

theorem three : D.u.length + D.q.length ≤ 3*side W := by
  simp only [q,List.length_append,D.lu,D.lv,D.lz,remPart]
  split <;> omega

theorem wideOK (ok : D.Accept R) : B (D.u.length+D.q.length-1) k ≤ width (D.scales R)+1 := by
  have t := Nat.le_trans (mono (Nat.le_trans (Nat.sub_le _ 1) D.three) k)
    (Examples.bPow _ k)
  have a := (D.values R ok 3 (by decide)).1
  have b := Nat.mul_le_mul_left (bankSize W) a
  have wide : (3*side W)^k ≤ bankSize W * ((W^3)^k) := by
    unfold side bankSize
    have hw := D.large
    rcases D.order with h|h
    · rw [h,Nat.pow_one,Nat.pow_one,Nat.mul_assoc,← Nat.pow_add]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
    · rw [h,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_assoc,← Nat.pow_add]
      exact Nat.mul_le_mul_right _ (by decide : 3^2≤16)
  have := Nat.le_trans t (Nat.le_trans wide b)
  simp only [scales,weight,width]
  omega

theorem firstSub {a b : Nat} (w : Word) (h : a≤b) : (w.take a).Sublist (w.take b) := by
  have t := List.take_sublist a (w.take b)
  rw [List.take_take,Nat.min_eq_left h] at t
  exact t

theorem digitOK (ok : D.Accept R) (j : Nat) :
    Digit R D.w k (D.val R j) (bankSize W) (D.pre (W^j)).length
       (c R (D.pre (W^j)) (k+1)) := by
  refine ⟨_,rfl,rfl,rfl,?_⟩
  intro y hy
  have h := D.enough
  have sub : (D.u.take y).Sublist D.fix := firstSub D.u (by omega)
  exact ⟨_,by simp [Nat.min_eq_left (show y ≤ D.u.length by omega)],
    fun _ hi _ hj => ok.1 _ (sub.subset hi) _ (sub.subset hj),
    fun _ hi _ hj => ok.2.1 _ (List.take_subset _ _ hi) _ ((D.subPre _).subset hj),
    canSelect D.nd (((List.take_sublist y D.u).append (D.subPre _)).trans D.sub)⟩

def partCost := ((((0+(D.pre (W^0)).length)+(D.pre (W^1)).length)+(D.pre (W^2)).length)+(D.pre (W^3)).length)
def portion (j : Nat) := c R (D.pre (W^j)) (k+1)
def startGain := (((0+D.portion R 0)+D.portion R 1)+D.portion R 2)+D.portion R 3
def base := baseline R D.w D.u D.q k (D.startGain R)
def pay := D.partCost + 4*bankSize W + (D.u.length+D.q.length)

theorem budgetEq : GP.Rows.budget (D.scales R)=4*bankSize W := by
  simp only [scales,weight,GP.Rows.budget];omega

theorem palette (ok : D.Accept R) :
    Template R D.w D.u D.q k (side W) (D.scales R) D.partCost (D.startGain R) := by
  have d := D.digitOK R ok
  have hw := D.large
  have ord := D.order
  refine ⟨by omega,.next (d 3) (.next (d 2) (.next (d 1) (.next (d 0) .nil))),
    ?_,D.roomOK R ok,Nat.le_of_eq D.lu.symm,ok.2.1,?_,D.wideOK R ok,?_⟩
  · rw [D.budgetEq R]
    intro m hm
    have s : (D.u.take m).Sublist D.fix := firstSub D.u hm
    have a := D.enough
    exact ⟨D.u.take m,by simp [Nat.min_eq_left (show m≤D.u.length by omega)],
      fun _ hi _ hj => ok.1 _ (s.subset hi) _ (s.subset hj),
      canSelect D.nd ((List.take_sublist m D.u).trans D.subU)⟩
  · rcases ord with rfl|rfl
    · have eq : D.z=[] := List.eq_nil_of_length_eq_zero (by simp [D.lz,remPart])
      unfold q
      rw [eq]
      exact .more (Nat.le_of_eq D.lv.symm) (by simp [Joined]) .empty
    · have z : D.z.length=side W := D.lz
      have g : Groups R (side W) 1 (D.z++[]) :=
        .more (Nat.le_of_eq z.symm) (by simp [Joined]) .empty
      rw [List.append_nil] at g
      exact .more (Nat.le_of_eq D.lv.symm) ok.2.2 g
  · intro l r e
    have h : (l++r).Sublist D.w := e ▸ D.subU
    have a : l.Sublist D.u := by rw [e];exact List.sublist_append_left _ _
    exact ⟨canSelect D.nd ((a.append (List.Sublist.refl _)).trans D.sub),
      canSelect D.nd ((List.sublist_append_right _ _).trans h)⟩

theorem core {E span : Nat} (ok : D.Accept R) (cnt : c R D.w 2+D.pay=E)
    (width : span ≤ (side W)^(k+1)) : CoreAt n E k span (D.base R) := by
  refine ⟨R,D.w,D.u,D.q,side W,D.scales R,D.partCost,D.startGain R,D.palette R ok,
    ?_,?_,rfl,Nat.le_trans width (Nat.le_add_right _ _)⟩
  · change D.w.length+4+3≤n
    have := D.mass
    omega
  · unfold GP.Rows.extra
    rw [D.budgetEq R]
    exact cnt

end Layout
end GP.Digits.Next
