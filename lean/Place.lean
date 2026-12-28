import Sizes
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Layout
variable {n k W : Nat} {D : Layout n k W} {R S T : Relation} {x y : Nat}

structure Concrete (D : Layout n k W) : Prop where
  full : D.w=desc (n-7)
  held : D.u++D.q=desc (D.u.length+D.q.length)
  balance : Measure n k W

theorem concreteExists (m : Measure n k W) : ∃ D : Layout n k W, D.Concrete := by
  let t := side W
  let b := remPart k t
  have sm : 100000*t ≤ n := m.small
  have pos : 1≤t := sidePos m.large
  have bl : b ≤ t := by unfold b remPart;split <;> omega
  have room : t+(t+b) ≤ n-7 := by omega
  let u := segment (b+t) t
  let v := segment b t
  let z := desc b
  have eq : u++(v++z) = desc (t+(t+b)) := by
    unfold u v z
    rw [show t+(t+b)=b+t+t by omega,descSplit (b+t) t,descSplit b t]
  have sub : (u++(v++z)).Sublist (desc (n-7)) := by
    rw [eq]
    obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le room
    rw [h,descSplit (t+(t+b)) j]
    exact List.sublist_append_right _ _
  let D : Layout n k W :=
    ⟨_,u,v,z,distinctDesc (n-7),by rw [descLen];omega,sub,
      segLen _ _,segLen _ _,descLen _,m.order,m.large⟩
  refine ⟨D,rfl,?_,m⟩
  change u++(v++z) = desc (u.length+(v++z).length)
  rw [List.length_append,show u.length=t from segLen _ _,show v.length=t from segLen _ _,
    show z.length=b from descLen _]
  exact eq

theorem apart {a b : Word} {x : Nat} (nd : (a++b).Nodup) (hx : x∈a) (hy : x∈b) : False := by
  induction a with
  | nil => simp at hx
  | cons i l ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with rfl|e
    · exact nd.1 (List.mem_append.mpr (Or.inr hy))
    · exact ih nd.2 e

theorem crossBlock (h : D.Concrete) {p : Nat → Nat}
    (big : ∀ i, i<3*side W → i ≤ p i) : D.Cross (edges p) := by
  have aux {a b : Word} (nd : (a++b).Nodup) (s : (a++b).Sublist (D.u++D.q)) :
      Joined (edges p) a b := by
    intro x hx y hy
    have ne : x≠y := by
      intro eq
      subst y
      exact apart nd hx hy
    have mx := s.subset (List.mem_append.mpr (Or.inl hx))
    have my := s.subset (List.mem_append.mpr (Or.inr hy))
    rw [h.held,descMem] at mx my
    have t := D.three
    have := big x (by omega)
    have := big y (by omega)
    by_cases xy : x<y
    · simp [edges,xy,show x<p y by omega]
    · simp [edges,xy,show y<x by omega,show y<p x by omega]
  have sq : D.q.Sublist (D.u++D.q) := List.sublist_append_right _ _
  exact ⟨aux D.ndq (List.Sublist.refl _),aux (D.ndq.sublist sq) sq⟩

theorem charge (D : Layout n k W) : D.pay ≤ 12*side W := by
  have cap (i : Nat) : (D.pre (W^i)).length≤2*side W := by
    have t := (D.subPre (W^i)).length_le
    have := D.three
    rw [D.lu] at this
    omega
  have := cap 0
  have := cap 1
  have := cap 2
  have := cap 3
  have := D.three
  have a := D.enough
  rw [D.lu] at a
  unfold pay partCost
  omega

theorem fixCost (D : Layout n k W) (R : Relation) : c R D.fix 2 ≤ 4096*side W := by
  have t := Nat.le_trans (cap R D.fix 2) (Examples.bPow _ _)
  have size : D.fix.length=4*bankSize W := by simp [fix,Nat.min_eq_left D.enough]
  rw [size,bankSize,← Nat.mul_assoc,Nat.mul_pow,← Nat.pow_mul] at t
  exact t

theorem space {E : Nat} (h : D.Concrete)
    (lo : 21*(side W*side W) ≤ E) (hi : E+20*n ≤ B n 2) : D.Feasible E := by
  have pos := sidePos D.large
  have small := h.balance.small
  have large := Nat.mul_le_mul_right (side W) pos
  rw [Nat.one_mul] at large
  have cnt := D.charge
  constructor
  · have j := crossBlock (p:=cliqueParam (3*side W)) h
      (by intro i hi;simp [cliqueParam,hi])
    obtain ⟨S,ok,eq,_⟩ := clear j
    refine ⟨S,ok,?_⟩
    rw [h.full,cliqueCnt (by omega) 1 (by decide)] at eq
    have b := Examples.bPow (3*side W) 2
    rw [Nat.mul_pow,Nat.pow_two (side W),show (3:Nat)^2=9 by decide] at b
    rw [show 1+1=2 by rfl] at eq
    rw [h.full]
    omega
  · have j := crossBlock (p:=id) h (fun _ _ => Nat.le_refl _)
    obtain ⟨S,ok,eq,_⟩ := clear j
    refine ⟨S,ok,?_⟩
    have := D.fixCost (edges id)
    have := tri n
    have := tri (n-7)
    have sq := squared (n-7) 7
    rw [Nat.sub_add_cancel (by omega : 7≤n)] at sq
    rw [h.full,GP.Rows.complete id (n-7) 2 (fun i _ => Nat.le_refl i)] at eq
    rw [h.full]
    omega

end Layout
end GP.Digits.Next
