import TMotion
namespace GP.Digits.Tall
open GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


theorem binLess (n h : Nat) : B n 2≤B (n-h) 2+h*n := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.succ_mul]
    by_cases g : h<n
    · have eq : n-h=n-(h+1)+1 := by omega
      rw [eq,pas2] at ih
      omega
    rw [Nat.sub_eq_zero_of_le (by omega : n≤h+1)];rw [Nat.sub_eq_zero_of_le (by omega : n≤h)] at ih;omega

namespace Tower
variable {n k W : Nat} {D : Tower n k W} {R S T : Relation}
structure Concrete (D : Tower n k W) : Prop where
  full : D.w=desc (n-aux k)
  tags : D.u++D.q=desc (D.u.length+D.q.length)

theorem reserved (m : Size n k W) :
    (k+1)*tall k W≤bar k W ∧ 2*bar k W+aux k+30≤n ∧ 1≤bar k W := by
  have t := topPos m.large
  have s := m.small
  refine ⟨Nat.mul_le_mul_right _ (by omega : k+1≤k+2),by omega,Nat.mul_pos (by omega) t⟩

theorem concreteExists (m : Size n k W) : ∃ D : Tower n k W, D.Concrete := by
  let t := tall k W
  let u := segment (k*t) t
  let q := desc (k*t)
  obtain ⟨p,h,_⟩ := reserved m
  rw [Nat.succ_mul] at p
  have room : k*t+t ≤ n-aux k := by unfold t;omega
  have eq : u++q = desc (k*t+t) := (descSplit _ _).symm
  have sub : (u++q).Sublist (desc (n-aux k)) := by
    rw [eq]
    obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le room
    rw [h,descSplit (k*t+t) j]
    exact List.sublist_append_right _ _
  let D : Tower n k W :=
    ⟨_,u,q,distinctDesc (n-aux k),by rw [descLen];omega,sub,segLen _ _,descLen _,m⟩
  refine ⟨D,rfl,?_⟩
  change u++q=desc (u.length+q.length)
  rw [show u.length=t from segLen _ _,show q.length=k*t from descLen _,Nat.add_comm t]
  exact eq

theorem crossBlock (h : D.Concrete) {p : Nat → Nat}
    (big : ∀ i, i<bar k W → i ≤ p i) : D.Cross (edges p) := by
  have a : ∀ x∈D.u++D.q, ∀ y∈D.u++D.q, x≠y → (edges p).edge x y=true := by
    intro x hx y hy ne
    rw [h.tags,descMem] at hx hy
    rw [D.held] at hx hy
    have := (reserved D.size).1
    have := big x (by omega)
    have := big y (by omega)
    by_cases xy : x<y
    · simp [edges,xy,show x<p y by omega]
    · simp [edges,xy,show y<x by omega,show y<p x by omega]
  constructor
  · intro x hx y hy
    exact a x (by simp [hx]) y (by simp [hy]) (by rintro rfl;exact Layout.apart D.ndq hx hy)
  exact Stack.complete D.lq (fun i hi j hj => a i (by simp [hi]) j (by simp [hj])) (D.nd.sublist D.subQ)

theorem cost (D : Tower n k W) (R : Relation) :
    D.pay+c R D.fix 2 ≤ expense k*tall k W := by
  have t := Nat.le_trans (cap R D.fix 2) (Examples.bPow _ _)
  have size : D.fix.length=depth k*chips k W := by simp [fix,Nat.min_eq_left D.enough]
  rw [size,loadEq,Nat.mul_pow,←sideSq] at t
  have c (j : Nat) : D.partCost j≤j*(k*tall k W) := by
    induction j with
    | zero => simp [partCost,sum]
    | succ j ih =>
      have q := (D.subPre (W^j)).length_le
      rw [D.lq] at q
      unfold partCost at *
      rw [sum,Nat.succ_mul]
      exact Nat.add_le_add ih q
  have u := D.enough
  rw [D.lu] at u
  unfold pay expense
  rw [D.held,Nat.add_mul (slots k^2),Nat.add_mul (depth k*k+1),Nat.add_mul (depth k*k),Nat.one_mul,Nat.mul_assoc (depth k)]
  have := c (depth k)
  omega

theorem costN (D : Tower n k W) (R : Relation) :
    D.pay+c R D.fix 2 ≤ n ∧ D.pay+c R D.fix 2 ≤ bar k W*bar k W := by
  have m := D.size.small
  have l := D.cost R
  have e := D.size.tiny
  have p := topPos D.size.large
  have a : tall k W≤bar k W := Nat.le_mul_of_pos_left _ (by omega : 0<k+2)
  have b := D.size.tiny
  have d := Nat.mul_le_mul (Nat.le_trans e a) a
  exact ⟨by
    exact Nat.le_trans l D.size.paid, Nat.le_trans l d⟩


theorem space {E : Nat} (h : D.Concrete)
    (lo : 2*(bar k W*bar k W) ≤ E) (hi : E+(aux k+20)*n ≤ B n 2) : D.Feasible E := by
  obtain ⟨le,len,pos⟩ := reserved D.size
  constructor
  · have j := crossBlock (p:=cliqueParam (bar k W)) h
      (by intro i hi;simp [cliqueParam,hi])
    obtain ⟨S,ok,eq,_⟩ := clear j
    refine ⟨S,ok,?_⟩
    rw [h.full,cliqueCnt (by omega) 1 (by decide)] at eq
    have b := Examples.bPow (bar k W) 2
    rw [Nat.pow_two] at b
    rw [show 1+1=2 by rfl] at eq
    rw [h.full]
    have := (D.costN S).2
    omega
  · have j := crossBlock (p:=id) h (fun _ _ => Nat.le_refl _)
    obtain ⟨S,ok,eq,_⟩ := clear j
    refine ⟨S,ok,?_⟩
    have := (D.costN (edges id)).1
    have := binLess n (aux k)
    rw [Nat.add_mul] at hi
    rw [h.full,GP.Rows.complete id (n-aux k) 2 (fun i _ => Nat.le_refl i)] at eq
    rw [h.full]
    omega

end Tower
end GP.Digits.Tall
