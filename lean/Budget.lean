import Fit
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000

open RowBounds.Digits hiding rectangle digits

theorem sqrtExists (e : Nat) : ∃ s : Nat, s*s ≤ e ∧ e < (s+1)*(s+1) := by
  induction e with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ e ih =>
    obtain ⟨s,a,b⟩ := ih
    by_cases h : e+1 < (s+1)*(s+1)
    · exact ⟨s,by omega,h⟩
    · exact ⟨s+1,by omega,Nat.lt_of_le_of_lt (by omega : e+1 ≤ (s+1)*(s+1))
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _))⟩

theorem cancelPos {t a b : Nat} (ht : 0<t) (h : t*a ≤ t*b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  exact Nat.not_lt_of_le h (Nat.mul_lt_mul_of_pos_left (by omega) ht)

/-- Integer form of the two regimes in A3. U is near n^(1/3).
    The required reserve is linear in C and L. -/
theorem budget (r e V Q U C L : Nat) (hu : 1 ≤ U)
    (hr : r ≤ U*U*U) (hv : V ≤ C*U)
    (hq : Q ≤ L*(U*U)*(U*U)*(U*U))
    (hmin : 16*((C+9*L+2)*(U*U)*(U*U)) ≤ e)
    (hgap : 4*e+8*((C+9*L+2)*(U*U)*(U*U)) ≤ r*r) :
    ∃ s l, Fit r e s l V Q := by
  let W := (U*U)*(U*U)
  let B := (C+9*L+2)*W
  have hw : 1 ≤ W := Nat.mul_pos (Nat.mul_pos hu hu) (Nat.mul_pos hu hu)
  have heq : B=C*W+9*(L*W)+2*W := by
    unfold B
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_assoc (C+9*L+2)] at hmin hgap
  change 16*B ≤ e at hmin
  change 4*e+8*B ≤ r*r at hgap
  obtain ⟨s,hs,ht⟩ := sqrtExists e
  have ss : 2 ≤ s := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul (show s+1 ≤ 2 by omega) (show s+1 ≤ 2 by omega)
    omega
  have hbs : 4*B ≤ s*s := by
    have h := Nat.mul_le_mul (show s+1 ≤ 2*s by omega) (show s+1 ≤ 2*s by omega)
    rw [show 2*s*(2*s)=2*2*(s*s) by ac_rfl] at h
    omega
  have sr : s ≤ r := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_lt_mul_of_lt_of_lt (show r < s by omega) (show r < s by omega)
    omega
  have us : U*U ≤ s := by
    apply Classical.byContradiction
    intro h
    have hh : s*s < W := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    omega
  let l := s/2
  have hl : 0<l := by unfold l; omega
  have sl : s ≤ 3*l := by unfold l; omega
  have ls : 2*l ≤ s := by unfold l; omega
  let z := RowBounds.Digits.blocks l Q
  have hz : l*l*z ≤ Q := by
    unfold z RowBounds.Digits.blocks
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have bound : s*z ≤ 9*(L*W) := by
    apply cancelPos (show 0<U*U from Nat.mul_pos hu hu)
    apply Nat.le_trans (Nat.mul_le_mul_right (s*z) us)
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right z (Nat.mul_le_mul sl sl))
    rw [show 3*l*(3*l)*z = 3*3*(l*l*z) by ac_rfl]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hz hq))
    unfold W
    change 9 * _ ≤ _ * (9 * _)
    apply Nat.le_of_eq
    ac_rfl
  have vc : s*V ≤ C*W := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans sr hr) hv)
    unfold W
    apply Nat.le_of_eq
    ac_rfl
  have sW : s ≤ W := by
    have le := Nat.mul_le_mul_left (U*U*U) hu
    rw [Nat.mul_one,Nat.mul_assoc (U*U) U U] at le
    exact Nat.le_trans sr (Nat.le_trans hr le)
  let a := V+helpers l Q
  have sa : s*a ≤ B := by
    change s*(V+(z+2)) ≤ B
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have small : 4*a ≤ s := by
    apply cancelPos (show 0<s by omega)
    rw [show s*(4*a)=4*(s*a) by ac_rfl]
    omega
  refine ⟨s,l,hl,ls,hs,ht,small,?_⟩
  apply RowBounds.Digits.room r a e (by omega)
  by_cases big : 4*s ≤ r
  · exact Or.inr ⟨s+1,by omega,by omega⟩
  · left
    have hh := Nat.mul_le_mul_right a (show r ≤ 4*s by omega)
    rw [Nat.mul_assoc 4] at hh
    rw [Nat.mul_assoc 2]
    omega

end GP.Digits
