import QGrid

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def v3 := (1+2*Z 2-2*Z 3)/120
def v4 := (1+3*(Z 2-3*Z 3+2*Z 4))/360
theorem value3 : 60*v3=2-10*integral false := by
  norm_num [v3,integral,main,correction];ring
theorem value4 : 24*v4=1/6-integral true := by
  norm_num [v4,integral,main,correction];ring
theorem linearLog {n h : ℕ} (lo : 2^h≤n) : (h:ℝ)+1≤n := by
  have t (k : ℕ) : k+1≤2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ];omega
  exact_mod_cast (t h).trans lo
theorem removeError {a b C : ℝ} (j : ℕ)
    (h : ∀ n : ℕ, 2≤n → a*(n:ℝ)^(j+1)≤b*(n:ℝ)^(j+1)+C*(n:ℝ)^j) : a ≤ b := by
  by_contra! p
  obtain ⟨n,t⟩ := exists_nat_gt (max (2:ℝ) (C/(a-b)))
  have l := (le_max_left _ _).trans t.le
  have r := (div_lt_iff₀ (by linarith : 0<a-b)).mp (lt_of_le_of_lt (le_max_right _ _) t)
  have f := h n (by exact_mod_cast l)
  rw [pow_succ] at f
  have g : (0:ℝ)<(n:ℝ)^j := pow_pos (by linarith) _
  linarith only [f,mul_lt_mul_of_pos_right r g]

theorem powers {n : ℕ} (hn : 2≤n) (j : ℕ) :
    (n:ℝ)^j ≤ (n:ℝ)^(j+1) := by
  rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1≤n by omega))

end GP.Q
