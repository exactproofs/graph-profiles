import QBase

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


theorem threeCost {n s A V w : ℝ} (hn : 1≤n) (hs : 1≤s)
    (la : 0≤A) (ha : A≤n) (lw : 0≤w) (hw : w≤1) (lv : 0≤V) (hv : V≤s) :
    |3*(n-2*A)*V-2*V*(1-2*w)| ≤ 10*n*s ∧ |-6*w| ≤ 6 := by
  have a : |n-2*A| ≤ n := abs_le.mpr (by constructor <;> linarith)
  have b : |1-2*w| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have h := mul_le_mul a hv lv (by linarith)
  constructor
  · apply (abs_sub _ _).trans
    simp only [abs_mul,abs_of_nonneg lv,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left b lv]
  rw [abs_mul,abs_neg,abs_of_nonneg lw,abs_of_pos (by norm_num : (0:ℝ)<6)]
  linarith
theorem fourCost {n s b A V w : ℝ} (hn : 1≤n) (_hs : 1≤s) (sn : s≤n)
    (lb : 0≤b) (hb : b≤n) (la : 0≤A) (ha : A≤n)
    (lw : 0≤w) (hw : w≤1) (lv : 0≤V) (hv : V≤s) :
    |6*(n-b-2*A)*(n+b-3*A)*V-8*(n-3*A)*(1-2*w)*V-3*V^2+6*(1-3*w+3*w^2)*V| ≤ 64*n^2*s ∧
    |-24*(n-b-2*A)*w-24*w^2+12*V| ≤ 100*n := by
  have a : |n-b-2*A| ≤ 2*n := abs_le.mpr (by constructor <;> linarith)
  have c : |n+b-3*A| ≤ 2*n := abs_le.mpr (by constructor <;> linarith)
  have f : |n-3*A| ≤ 2*n := abs_le.mpr (by constructor <;> linarith)
  have h : |1-2*w| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have j : |1-3*w+3*w^2| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (w-1/2)])
  have ac := mul_le_mul a c (abs_nonneg _) (by linarith)
  have fh := mul_le_mul f h (abs_nonneg _) (by linarith)
  have nn : n≤n^2 := by nlinarith
  have nV := mul_le_mul nn hv lv (by positivity)
  have aV := mul_le_mul ac hv lv (by positivity)
  have fV := mul_le_mul_of_nonneg_right fh lv
  have jV := mul_le_mul_of_nonneg_right j lv
  constructor
  · apply (abs_add _ _).trans
    apply (add_le_add_right (abs_sub _ _) _).trans
    apply (add_le_add_right (add_le_add_right (abs_sub _ _) _) _).trans
    simp only [abs_mul,abs_pow,abs_of_nonneg lv]
    norm_num
    linarith [show V^2≤n*V by nlinarith,show V≤n*V by nlinarith]
  apply (abs_add _ _).trans
  apply (add_le_add_right (abs_sub _ _) _).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg lv,abs_of_nonneg lw]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left hw (abs_nonneg (n-b-2*A))]

end GP.Q
