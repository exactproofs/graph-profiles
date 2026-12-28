import TStack
namespace GP.Digits.Tall
open GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


def depth (k : Nat) := 2*k
def aux (k : Nat) := depth k+3
def tall (k W : Nat) := W^(depth k)
def chips (k W : Nat) := (k+1)^k*W^k
def slots (k : Nat) := depth k*(k+1)^k
def expense (k : Nat) := slots k ^ 2+(depth k*k+1+(k+1))
def loss (k : Nat) := (aux k*2)^(depth k)
def bar (k W : Nat) := (k+2)*tall k W

structure Size (n k W : Nat) : Prop where
  ord : 1≤k
  large : slots k+1≤W
  tiny : expense k ≤ tall k W
  small : (k+2)*bar k W+2*bar k W+aux k+30≤n
  paid : expense k*tall k W≤n
  jump : aux k*n^k ≤ tall k W^(k+1)
  gap : tall k W ≤ loss k*(root n (k+1))^k

theorem topPos {k W : Nat} (h : slots k+1≤W) : 1≤tall k W := Nat.pow_pos (by omega)
theorem loadEq (k W : Nat) : depth k*chips k W=slots k*W^k := by
  unfold slots chips;rw [Nat.mul_assoc]
theorem sideSq (k W : Nat) : tall k W=(W^k)^2 := by
  unfold tall depth;rw [←Nat.pow_mul,Nat.mul_comm 2]

structure Tower (n k W : Nat) where
  w : Word
  u : Word
  q : Word
  nd : w.Nodup
  mass : w.length+aux k=n
  sub : (u++q).Sublist w
  lu : u.length=tall k W
  lq : q.length=k*tall k W
  size : Size n k W

namespace Tower
variable {n k W : Nat} (D : Tower n k W) (R : Relation)
def pre (a : Nat) := preQ (tall k W) a k D.q
def fix := D.u.take (depth k*chips k W)
def Cross := Joined R D.u D.q ∧ Stack R (tall k W) k D.q
def Accept := Independent R D.fix ∧ D.Cross R
def val (j : Nat) := c R (D.pre (W^j)) k
def scales : Nat → Scales
  | 0 => []
  | j+1 => (D.val R j,chips k W)::scales j
def partCost (m : Nat) := sum (fun j => (D.pre (W^j)).length) m
def portion (j : Nat) := c R (D.pre (W^j)) (k+1)
def startGain := sum (D.portion R) (depth k)
def base := baseline R D.w D.u D.q k (D.startGain R)
def pay := D.partCost (depth k)+depth k*chips k W+(D.u.length+D.q.length)
theorem subPre (a : Nat) : (D.pre a).Sublist D.q := subPreQ _ _ _ _
theorem subQ : D.q.Sublist D.w := (List.sublist_append_right _ _).trans D.sub
theorem subU : D.u.Sublist D.w := (List.sublist_append_left _ _).trans D.sub
theorem enough : depth k*chips k W ≤ D.u.length := by
  have := D.size.large
  have l := Nat.pow_le_pow_right (by omega : 1≤W) D.size.ord
  rw [Nat.pow_one] at l
  rw [D.lu,loadEq,sideSq,Nat.pow_two]
  exact Nat.mul_le_mul_right _ (by omega)

theorem values (ok : D.Accept R) (j : Nat) (hj : j≤depth k) :
    (W^j)^k ≤ D.val R j ∧ D.val R j ≤ (k*W^j)^k ∧ (j=0 → D.val R j≤1) := by
  have := D.size.large
  have g : Stack R (W^j) k (D.pre (W^j)) :=
    ok.2.2.take (Nat.pow_le_pow_right (by omega) hj)
  have a := cap R (D.pre (W^j)) k
  rw [g.len] at a
  refine ⟨g.groups.many,Nat.le_trans a (Examples.bPow _ _),?_⟩
  rintro rfl
  have diag (m : Nat) : B m m=1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pascal,small (by omega : m<m+1),ih]
  simpa [val,diag] using a

theorem step (ok : D.Accept R) (j : Nat) (hj : j<depth k) :
    D.val R (j+1) ≤ chips k W*D.val R j := by
  have a := (D.values R ok (j+1) hj).2.1
  have b := (D.values R ok j (by omega)).1
  rw [Nat.pow_succ W j,Nat.mul_pow,Nat.mul_pow,Nat.mul_comm _ (W^k),← Nat.mul_assoc] at a
  exact Nat.le_trans a (Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by omega : k≤k+1) _)) b)

theorem fit (ok : D.Accept R) (j : Nat) (hj : j≤depth k) : room (D.scales R j) := by
  induction j with
  | zero => exact True.intro
  | succ j ih =>
    rw [scales,room]
    refine ⟨?_,ih (by omega)⟩
    cases j with
    | zero => exact (D.values R ok 0 (by omega)).2.2 rfl
    | succ j =>
      have := D.step R ok j (by omega)
      rw [scales,width]
      omega

theorem held : D.u.length+D.q.length=(k+1)*tall k W := by
  rw [D.lu,D.lq,Nat.succ_mul,Nat.add_comm]
theorem wideOK (ok : D.Accept R) : B (D.u.length+D.q.length-1) k ≤ width (D.scales R (depth k))+1 := by
  have t := Nat.le_trans (mono (Nat.sub_le (D.u.length+D.q.length) 1) k) (Examples.bPow _ k)
  rw [D.held,Nat.mul_pow,tall] at t
  have po : 1≤depth k := by unfold depth;have := D.size.ord;omega
  generalize he : depth k = m at t ⊢
  cases m with
  | zero => omega
  | succ j =>
    have a := (D.values R ok j (by omega)).1
    rw [Nat.pow_succ W j,Nat.mul_pow,Nat.mul_comm _ (W^k),←Nat.mul_assoc ((k+1)^k)] at t
    have le := Nat.le_trans t (Nat.mul_le_mul_left (chips k W) a)
    rw [scales,width,D.held,tall,he,Nat.pow_succ W j]
    omega

theorem digitOK (ok : D.Accept R) (j : Nat) :
    Digit R D.w k (D.val R j) (chips k W) (D.pre (W^j)).length
       (c R (D.pre (W^j)) (k+1)) := by
  refine ⟨_,rfl,rfl,rfl,?_⟩
  intro y hy
  have h := D.enough
  have p := Nat.mul_le_mul_right (chips k W) (show 1≤depth k by have := D.size.ord;unfold depth;omega)
  rw [Nat.one_mul] at p
  have sub : (D.u.take y).Sublist D.fix := Layout.firstSub D.u (by omega)
  exact ⟨_,by simp [Nat.min_eq_left (show y ≤ D.u.length by omega)],
    fun _ hi _ hj => ok.1 _ (sub.subset hi) _ (sub.subset hj),
    fun _ hi _ hj => ok.2.1 _ (List.take_subset _ _ hi) _ ((D.subPre _).subset hj),
    canSelect D.nd (((List.take_sublist y D.u).append (D.subPre _)).trans D.sub)⟩


theorem scaleCounts (j : Nat) :
    (D.scales R j).length=j ∧ GP.Rows.budget (D.scales R j)=j*chips k W := by
  induction j with
  | zero => simp [scales,GP.Rows.budget]
  | succ j ih => rw [scales,List.length_cons,GP.Rows.budget,ih.1,ih.2,Nat.succ_mul];omega

theorem palette (ok : D.Accept R) :
    Template R D.w D.u D.q k (tall k W) (D.scales R (depth k)) (D.partCost (depth k)) (D.startGain R) := by
  have bank (j : Nat) : Bank R D.w k (D.scales R j) (D.partCost j) (sum (D.portion R) j) := by
    induction j with
    | zero => exact .nil
    | succ j ih => exact .next (D.digitOK R ok j) ih
  refine ⟨D.size.ord,bank _,?_,D.fit R ok _ (Nat.le_refl _),Nat.le_of_eq D.lu.symm,
      ok.2.1,ok.2.2.groups,D.wideOK R ok,?_⟩
  · rw [(D.scaleCounts R _).2]
    intro m hm
    have s : (D.u.take m).Sublist D.fix := Layout.firstSub D.u hm
    have a := D.enough
    exact ⟨D.u.take m,by simp [Nat.min_eq_left (show m≤D.u.length by omega)],
      fun _ hi _ hj => ok.1 _ (s.subset hi) _ (s.subset hj),
      canSelect D.nd ((List.take_sublist m D.u).trans D.subU)⟩
  · intro l r e
    have h : (l++r).Sublist D.w := e ▸ D.subU
    have a : l.Sublist D.u := by rw [e];exact List.sublist_append_left _ _
    exact ⟨canSelect D.nd ((a.append (List.Sublist.refl _)).trans D.sub),
      canSelect D.nd ((List.sublist_append_right _ _).trans h)⟩


theorem core {E span : Nat} (ok : D.Accept R) (cnt : c R D.w 2+D.pay=E)
    (wide : span ≤ tall k W^(k+1)) : CoreAt n E k span (D.base R) := by
  refine ⟨R,D.w,D.u,D.q,tall k W,D.scales R (depth k),D.partCost (depth k),D.startGain R,
    D.palette R ok,?_,?_,rfl,Nat.le_trans wide (Nat.le_add_right _ _)⟩
  · rw [(D.scaleCounts R _).1,Nat.add_assoc];exact Nat.le_of_eq D.mass
  · unfold GP.Rows.extra
    rw [(D.scaleCounts R _).2]
    exact cnt
end Tower
end GP.Digits.Tall
