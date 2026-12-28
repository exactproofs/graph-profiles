import TPlace
namespace GP.Digits.Tall
open GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


namespace Tower
variable {n k W : Nat} {D : Tower n k W} {R S T : Relation}
theorem initialBound (D : Tower n k W) (R : Relation) :
    c R D.w (k+2) ≤ D.base R ∧ D.base R ≤ c R D.w (k+2)+aux k*n^(k+1) := by
  have up {v : Word} (hv : v.Sublist D.w) : c R v (k+1) ≤ n^(k+1) :=
    Nat.le_trans (cap R _ _) (Nat.le_trans (mono (Nat.le_trans hv.length_le
      (show D.w.length≤n by have := D.mass;omega)) _) (Examples.bPow _ _))
  have a := up D.subU
  have b := up D.subQ

  have agg (j : Nat) : sum (D.portion R) j ≤ j*n^(k+1) := by
    induction j with
    | zero => simp [sum]
    | succ j ih =>
      rw [sum,Nat.succ_mul]
      exact Nat.add_le_add ih (up ((D.subPre (W^j)).trans D.subQ))
  have a0 := agg (depth k)
  unfold base baseline startGain aux
  rw [Nat.add_mul,show 3*n^(k+1)=n^(k+1)+n^(k+1)+n^(k+1) by omega]
  omega

def upperC (k : Nat) := aux k*expense k*loss k

theorem maximum {E : Nat} (h : D.Concrete)
    (lo : 2*(bar k W*bar k W) ≤ E) (hi : E+(aux k+20)*n ≤ B n 2) :
    ∃ T : Relation, D.Accept T ∧ c T D.w 2+D.pay=E ∧
      ∀ q, Row n E (k+2) q → q ≤ D.base T+upperC k*n^k*(root n (k+1))^k := by
  obtain ⟨a,r,hr,ed⟩ := splitEdges E
  have ta := tri a
  obtain ⟨_,len,pos⟩ := reserved D.size
  have low : bar k W≤a := by
    by_cases b : a<bar k W
    · have := Nat.mul_le_mul (Nat.le_of_lt b) (Nat.le_of_lt b)
      have := Nat.mul_le_mul_right (bar k W) pos
      omega
    omega
  have high : a+2≤n-aux k := by
    by_cases b : n-(aux k+2)≤a
    · have := mono b 2
      have z := binLess n (aux k+2)
      rw [Nat.add_mul] at hi z
      omega
    omega
  let R := edges (profile a r 0)
  have j : D.Cross R := crossBlock h (by
    intro i hi
    simp [profile,show i<a by omega,show i≤a by omega])
  have cnt (i : Nat) (ip : 1≤ i) :
      c R D.w (i+1)=B a (i+1)+B r i := by
    rw [h.full,witnessCount (Nat.le_of_lt hr) (Nat.zero_le _) high i ip,small ip,Nat.add_zero]
  have e : c R D.w 2=E := by
    have eq := cnt 1 (by decide)
    rw [b1] at eq
    exact eq.trans ed.symm
  obtain ⟨T,ok,num,_,up⟩ := tune (space h lo hi) j
  refine ⟨T,ok,num,fun q hq => ?_⟩
  have init := (D.initialBound R).1
  have t := cnt (k+1) (by omega)
  have mx := upperRow hr ed hq
  have le : q≤D.base R := Nat.le_trans mx (Nat.le_trans (Nat.le_of_eq t.symm) init)
  apply Nat.le_trans le
  apply Nat.le_trans up
  apply Nat.add_le_add_left

  rw [e,Nat.add_sub_cancel_left]
  have z := Nat.le_trans (D.cost R) (Nat.mul_le_mul_left _ D.size.gap)
  rw [Nat.add_comm (c R D.fix 2)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ z)
  unfold upperC
  exact Nat.le_of_eq (by ac_rfl)

end Tower
end GP.Digits.Tall
