import Grid
import Polynomial
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


/-- The area under the complementary triangle-density curve is
    approximated on finite grids. Neither F nor M occurs here. -/
def Below (j v : Nat) := ∀ n : Nat, 2≤n →
  (60*v+3*j)*n^5 ≤ j*(10*area n+390*n^3)

theorem powerSmall {n : Nat} (hn : 2≤n) :
    1 ≤ n^3 ∧ n ≤ n^3 ∧ n^2 ≤ n^3 := by
  have a : n≤n^2 := by rw [Nat.pow_two];simpa using Nat.mul_le_mul_left n (show 1≤n by omega)
  have b : n^2≤n^3 := by rw [Nat.pow_succ n 2];simpa using Nat.mul_le_mul_left (n^2) (show 1≤n by omega)
  omega

theorem floorExists (j : Nat) : ∃ v, Below j v ∧ ¬Below j (v+1) := by
  have zero : Below j 0 := by
    intro n hn
    have := polynomial hn
    have := powerSmall hn
    rw [Nat.mul_zero,Nat.zero_add,show 3*j*n^5=j*(3*n^5) by ac_rfl]
    exact Nat.mul_le_mul_left j (by omega)
  let r := j*(10*area 2+390*2^3)
  have fail : ¬Below j (r+1) := by
    intro bad
    have h := bad 2 (by decide)
    change (60*(r+1)+3*j)*32 ≤ r at h
    omega
  obtain ⟨v,h,m⟩ := smallest (P:=fun i => ¬Below j i) ⟨r+1,fail⟩
  cases v with
  | zero => exact False.elim (h zero)
  | succ v =>
    refine ⟨v,?_,h⟩
    apply Classical.byContradiction
    intro no
    have := m v no
    omega

noncomputable def volume (j : Nat) := Classical.choose (floorExists j)

theorem volumeSpec (j : Nat) : Below j (volume j) ∧ ¬Below j (volume j+1) :=
  Classical.choose_spec (floorExists j)

/-- Infinite lower and upper cuts of a single coefficient. -/
theorem between {n m : Nat} (hn : 2≤n) (hm : 2≤m) :
    m^5*(10*area n) ≤ n^5*(10*area m+390*m^3)+m^5*(10*n^3) := by
  have a := (areaComparison (t:=m) (by omega) hn).1
  have b := (areaComparison (t:=n) (by omega) hm).2
  rw [Nat.mul_comm m n] at a
  rw [Nat.mul_left_comm (n^5) 39] at b
  rw [Nat.mul_add (n^5),Nat.mul_left_comm (m^5) 10,
    Nat.mul_left_comm (n^5) 10,Nat.mul_left_comm (n^5) 390,
    Nat.mul_left_comm (m^5) 10]
  omega

theorem coefficient {n : Nat} (hn : 2≤n) :
    5*volume (12*n^5)+3*n^5 ≤ 10*area n+390*n^3 ∧
    10*area n ≤ 5*volume (12*n^5)+3*n^5+10*n^3+5 := by
  let v := volume (12*n^5)
  obtain ⟨low,high⟩ := volumeSpec (12*n^5)
  constructor
  · have g := low n hn
    rw [Nat.mul_comm (60*_+_),Nat.mul_assoc 12, Nat.mul_left_comm 12] at g
    have := cancelPos (show 0<n^5 from Nat.pow_pos (by omega)) g
    omega
  apply Nat.le_of_not_gt
  intro neg
  apply high
  intro m hm
  have h := between hn hm
  have step := Nat.mul_le_mul_left (m^5) (show
    5*(v+1)+3*n^5+10*n^3 ≤ 10*area n by unfold v;omega)
  rw [Nat.mul_add] at step
  have t : m^5*(5*(v+1)+3*n^5) ≤ n^5*(10*area m+390*m^3) := by omega
  change (60*(v+1)+3*(12*n^5))*_ ≤ _
  rw [show 60*(v+1)+3*(12*n^5)=12*(5*(v+1)+3*n^5) by omega,
    Nat.mul_assoc 12, Nat.mul_comm _ (m^5),Nat.mul_assoc 12 (n^5)]
  exact Nat.mul_le_mul_left _ t

end GP.Tri
