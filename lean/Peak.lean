import Place
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem splitEdges (E : Nat) : ∃ a r, r<a ∧ E=B a 2+r := by
  induction E with
  | zero => exact ⟨1,0,by decide,by decide⟩
  | succ E ih =>
    obtain ⟨a,r,h,g⟩ := ih
    by_cases small : r+1<a
    · exact ⟨a,r+1,small,by omega⟩
    exact ⟨a+1,0,by omega,by rw [pas2];omega⟩

theorem upperRow {n k E a r q : Nat} (hr : r<a) (ed : E=B a 2+r)
    (row : Row n E (k+2) q) : q≤B a (k+2)+B r (k+1) := by
  obtain ⟨G,_,e,h⟩ := row
  rw [← h]
  exact colex G.rel (k+1) (by omega) G.w a r hr (e.trans ed)

theorem sparseRow {n k W E q : Nat} (m : Measure n k W) (low : E < 21*(side W*side W))
    (row : Row n E (k+2) q) : q ≤ C34*n^(k+1) := by
  obtain ⟨a,r,h,e⟩ := splitEdges E
  have cap := Nat.le_trans (upperRow h e row)
    (Nat.add_le_add_left (mono (Nat.le_of_lt h) (k+1)) (B a (k+2)))
  rw [← pascal] at cap
  have pos := sidePos m.large
  have ab : a+1 ≤ 10*side W := by
    have := tri a
    have l := Nat.mul_le_mul_right (side W) pos
    rw [Nat.one_mul] at l
    by_cases large : 10*side W ≤ a
    · have cmp := Nat.mul_le_mul large large
      rw [show 10*side W*(10*side W)=100*(side W*side W) by
           change _=10*10*(side W*side W);ac_rfl] at cmp
      have g := Nat.mul_le_mul_right a (show 10 ≤ a by omega)
      omega
    omega
  apply Nat.le_trans cap
  apply Nat.le_trans (mono ab _) 
  apply Nat.le_trans (Examples.bPow _ _)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ m.sparse)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by rcases m.order with rfl|rfl <;> decide)

namespace Layout
variable {n k W : Nat} {D : Layout n k W} {R S T : Relation} {x y : Nat}


theorem initialBound (D : Layout n k W) (R : Relation) :
    c R D.w (k+2) ≤ D.base R ∧ D.base R ≤ c R D.w (k+2)+6*n^(k+1) := by
  have up {v : Word} (hv : v.Sublist D.w) : c R v (k+1) ≤ n^(k+1) :=
    Nat.le_trans (cap R _ _) (Nat.le_trans (mono (Nat.le_trans hv.length_le
      (show D.w.length≤n by have := D.mass;omega)) _) (Examples.bPow _ _))
  have a := up D.subU
  have b := up D.subQ
  have l := up ((D.subPre (W^0)).trans D.subQ)
  have f := up ((D.subPre (W^1)).trans D.subQ)
  have h := up ((D.subPre (W^2)).trans D.subQ)
  have g := up ((D.subPre (W^3)).trans D.subQ)
  unfold base baseline startGain portion
  omega

theorem maximum {E : Nat} (h : D.Concrete)
    (lo : 21*(side W*side W) ≤ E) (hi : E+20*n ≤ B n 2) :
    ∃ T : Relation, D.Accept T ∧ c T D.w 2+D.pay=E ∧
      ∀ q, Row n E (k+2) q → q ≤ D.base T+C34*n^k*(root n (k+1))^k := by
  obtain ⟨a,r,hr,ed⟩ := splitEdges E
  have ta := tri a
  have pos := sidePos D.large
  have size := h.balance.small
  have low : 3*side W≤a := by
    by_cases b : a≤3*side W
    · have := Nat.mul_le_mul b b
      rw [show 3*side W*(3*side W)=9*(side W*side W) by
           change _=3*3*(side W*side W);ac_rfl] at this
      have := Nat.mul_le_mul_right (side W) pos
      omega
    omega
  have high : a+2≤n-7 := by
    by_cases b : n-9≤a
    · have := mono b 2
      have := tri (n-9)
      have := tri n
      have sq := squared (n-9) 9
      rw [Nat.sub_add_cancel (by omega : 9≤n)] at sq
      omega
    omega
  let R := edges (profile a r 0)
  have j : D.Cross R := crossBlock h (by
    intro i hi
    simp [profile,show i<a by omega,show i≤a by omega])
  have cnt (i : Nat) (ip : 1≤i) :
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
  rw [show (c R D.fix 2+(c R D.w 2+D.pay-E))*(7*n^k)=
     (7*(c R D.fix 2+(c R D.w 2+D.pay-E)))*n^k by ac_rfl,
     Nat.mul_right_comm C34 (n^k)]
  apply Nat.mul_le_mul_right
  have := D.charge
  have := D.fixCost R
  have := h.balance.loss
  unfold C34
  omega

end Layout
end GP.Digits.Next
