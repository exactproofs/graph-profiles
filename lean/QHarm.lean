import QLift

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def harmonic : ℕ → ℝ
  | 0 => 0
  | m+1 => harmonic m+1/((m:ℝ)+1)
theorem harMono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro m; rw [harmonic];exact le_add_of_nonneg_right (by positivity)
theorem block (m t : ℕ) :
    harmonic (m+t) ≤ harmonic m+(t:ℝ)/((m:ℝ)+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc,harmonic]
    push_cast
    have le := one_div_le_one_div_of_le (by positivity : 0<(m:ℝ)+1)
      (by linarith [Nat.cast_nonneg (α:=ℝ) t] : (m:ℝ)+1≤m+t+1)
    rw [add_div];linarith
theorem harTwo (h : ℕ) : harmonic (2^h) ≤ (h:ℝ)+1 := by
  induction h with
  | zero => norm_num [harmonic]
  | succ h ih =>
    rw [pow_succ,mul_two]
    have a := block (2^h) (2^h)
    have b : ((2^h:ℕ):ℝ)/(((2^h:ℕ):ℝ)+1)≤1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    rw [Nat.cast_succ];linarith
theorem harBound {n h : ℕ} (hi : n<2^(h+1)) :
    harmonic (B n 2) ≤ 3*((h:ℝ)+1) := by
  have t := tri n
  have bd : B n 2 ≤ 2^(h+1+(h+1)) := by
    rw [pow_add]
    exact (show B n 2≤n*n by omega).trans (Nat.mul_le_mul hi.le hi.le)
  have := (harMono bd).trans (harTwo _)
  push_cast at this;linarith [Nat.cast_nonneg (α:=ℝ) h]

end GP.Q
