import QBase

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def poly (L u : ℝ) := 3*u^4+L*u^3
def sl (L x : ℝ) := 3*x^2+L*x
def su (L a x : ℝ) := 3*(a^2+x^2)+L*(a^2+a*x+x^2)/(a+x)

theorem chord {L x a y : ℝ} (l : 0≤L) (p : 0<a) (o : 0≤x)
    (hy : y≤a) (extra : -a≤y ∨ -L≤3*y) :
    ∃ i : ℕ, poly L y - i*poly L a ≤ sl L x*(y^2-i*a^2) ∧
      poly L y-i*poly L a ≤ su L a x*(y^2-i*a^2) := by
  have pos : 0<a+x := by linarith
  have se : (a+x)*su L a x = 3*(a+x)*(a^2+x^2)+L*(a^2+a*x+x^2) := by
    unfold su;field_simp;ring
  have h : sl L x ≤ su L a x := by
    apply le_of_mul_le_mul_left _ pos
    rw [se]
    unfold sl
    linarith only [show 0≤3*(a+x)*a^2+L*a^2 by positivity]
  by_cases small : y^2≤x^2
  · have le : poly L y≤sl L x*y^2 := by
      have yy : y≤x := by nlinarith
      have g := mul_le_mul_of_nonneg_left (show 3*y^2+L*y≤sl L x by
        unfold sl;nlinarith) (sq_nonneg y)
      unfold poly;linarith
    refine ⟨0,?_⟩
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    exact ⟨le,le.trans (mul_le_mul_of_nonneg_right h (sq_nonneg y))⟩
  have high : x≤|y| := by nlinarith [sq_abs y,abs_nonneg y]
  by_cases far : |y|≤a
  · have yy : poly L y≤poly L |y| := by
      rcases le_total 0 y with good|bad
      · rw [abs_of_nonneg good]
      rw [abs_of_nonpos bad]
      unfold poly
      linarith [show 0≤L*(-y)^3 by exact mul_nonneg l (pow_nonneg (by linarith) _)]
    have t : poly L |y|-poly L a ≤ su L a x*(|y|^2-a^2) := by
      apply le_of_mul_le_mul_left _ pos
      rw [←mul_assoc (a+x) (su _ _ _),se]
      have g := mul_nonneg (mul_nonneg (sub_nonneg.mpr far) (sub_nonneg.mpr high))
        (show 0≤3*(a+x)*(a+|y|)*(|y|+x)+L*(a*|y|+a*x+|y| * x) by positivity)
      unfold poly
      linarith only [g]
    rw [sq_abs] at t
    have low : y^2-a^2≤0 := by nlinarith [sq_abs y,abs_nonneg y]
    refine ⟨1,?_⟩
    simp only [Nat.cast_one,one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonpos_right h low],by linarith⟩
  have b : y < -a := by rw [abs_le] at far; exact lt_of_not_ge (fun e => far ⟨e,hy⟩)
  have f : poly L y≤0 := by
    have := mul_nonpos_of_nonpos_of_nonneg
      (show y^3≤0 by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (show y≤0 by linarith)])
      (show 0≤3*y+L by rcases extra with e|e <;> linarith)
    unfold poly;linarith
  refine ⟨0,?_⟩
  simp only [Nat.cast_zero,zero_mul,sub_zero]
  have z : 0≤sl L x := by unfold sl;positivity
  exact ⟨f.trans (mul_nonneg z (sq_nonneg _)), f.trans (mul_nonneg (z.trans h) (sq_nonneg _))⟩

end GP.Q
