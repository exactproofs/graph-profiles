import Weights
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


theorem sector {n E U : Nat} (h : ¬top n U E) :
    ∃ i : Nat, i<U ∧ i*(n*n) ≤ (i+1)*(2*E) ∧ (i+2)*(2*E) ≤ (i+1)*(n*n) := by
  unfold top at *
  induction U with
  | zero => simp at h
  | succ U ih =>
    by_cases b : U*(n*n) ≤ (U+1)*(2*E)
    · exact ⟨U,by omega,b,Nat.le_of_lt (Nat.lt_of_not_ge h)⟩
    obtain ⟨i,hi,t⟩ := ih b
    exact ⟨i,by omega,t⟩

theorem interior {n E U W C : Nat} (good : ¬removed n U W E)
    (wide : C*n ≤ W) (large : C*(U+1) ≤ n) :
    C*n < 2*E ∧ 2*E+C*n < n*n := by
  have above : ¬strip n W 0 E := fun g => good (Or.inr ⟨0,by omega,g⟩)
  simp [strip] at above
  have h : ¬top n U E := fun g => good (Or.inl g)
  unfold top at h
  have t := Nat.mul_le_mul_right n large
  rw [Nat.mul_comm C (U+1),Nat.mul_assoc] at t
  have right : (U+1)*(2*E+C*n) < (U+1)*(n*n) := by
    rw [Nat.mul_add,Nat.succ_mul U (n*n)]
    omega
  by_cases c : 2*E+C*n < n*n
  · exact ⟨by omega,c⟩
  have := Nat.mul_le_mul_left (U+1) (show n*n ≤ 2*E+C*n by omega)
  omega

theorem forLarge {n U C : Nat} (r : Root n 3 U) (big : (4*(C+6))^3 < n) :
    C*(U+1) ≤ n ∧ 6*(U+1) ≤ n ∧ ∀ L, C*n ≤ widthK L*U^4 := by
  obtain ⟨hu,lo,hi⟩ := r
  have um : 4*(C+6)<U := orderPower (Nat.lt_of_lt_of_le big hi)
  have f : (C+6)*(U+1) ≤ (U-1)^3 := by
    have le : U+1 ≤ 2*(U-1) := by omega
    apply Nat.le_trans (Nat.mul_le_mul_left (C+6) le)
    have m := Nat.mul_le_mul_left (U-1) (show 1 ≤ U-1 by omega)
    rw [Nat.mul_one] at m
    rw [← Nat.mul_assoc,Nat.pow_succ,Nat.pow_succ,Nat.pow_one]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at f
  refine ⟨by omega,by omega,fun L => ?_⟩
  have w : 1 ≤ widthK L := by unfold widthK;omega
  apply Nat.le_trans _ (show U^4 ≤ widthK L*U^4 by simpa using Nat.mul_le_mul_right (U^4) w)
  rw [Nat.pow_succ,Nat.mul_comm (U^3)]
  exact Nat.mul_le_mul (by omega) hi

end GP.Digits
