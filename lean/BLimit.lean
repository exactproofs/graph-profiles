import BSmall
import AreaCounts

noncomputable section
namespace GP.Marked
open GP GP.Rows
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

open Filter GP.Affine
open scoped Topology
variable {d : ℕ} {b : ℕ → ℕ}

def bias (d : ℕ) : ℝ := -(((d:ℝ)-2)/(2*(d.factorial:ℝ)))
def dev (d n : ℕ) := ((M n d:ℝ) - volumeZ (d-2)*(n:ℝ)^(d+2))/(n:ℝ)^(d+1)

/-- All orders use the ordinary graph theorem and its single geometric coefficient. -/
theorem second (hd : 3 ≤ d) : Tendsto (dev d) atTop (𝓝 (bias d)) := by
  simpa only [dev, bias, Joint.count_eq, Joint.coefficient_eq d hd] using
    Joint.second_limit d hd

theorem leading (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ => (M n d:ℝ)/(n:ℝ)^(d+2)) atTop (𝓝 (volumeZ (d-2))) := by
  have t := Joint.leading_limit d hd
  change Tendsto _ _ (𝓝 (Joint.coefficient d)) at t
  simpa only [Joint.count_eq, Joint.coefficient_eq d hd] using t

theorem share (hd : 3 ≤ d) (h : small b) :
    Tendsto (fun n => (M (rest b n) d:ℝ)/M n d) atTop (𝓝 1) := by
  have pos := volumePositive hd
  have t := (((leading hd).comp (restTop h)).mul (powers (d+2) h)).div (leading hd) pos.ne'
  rw [mul_one,div_self pos.ne'] at t
  apply t.congr'
  filter_upwards [sizeRoom h] with n hn
  have p : (0:ℝ)<rest b n := by exact_mod_cast (show 0<rest b n by unfold rest;omega)
  simp only [Pi.div_apply,Function.comp_apply]
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ p.ne'),div_div_div_cancel_right₀]
  exact pow_ne_zero _ (by exact_mod_cast (show n≠0 by omega))

theorem smallDivide {f : ℕ → ℝ} (t : Tendsto f atTop (𝓝 0)) (b : ℕ → ℕ) :
    Tendsto (fun n => f n / (b n:ℝ)) atTop (𝓝 0) := by
  have a : Tendsto (fun n => |f n|) atTop (𝓝 0) := by simpa using t.abs
  have z : Tendsto (fun n => -|f n|) atTop (𝓝 0) := by simpa using a.neg
  have e (n : ℕ) : |f n/(b n:ℝ)| ≤ |f n| := by
    by_cases c : b n=0
    · simp [c]
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (b n))]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast (show 1≤b n by omega))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' z a
    (Eventually.of_forall (fun n => (abs_le.mp (e n)).1))
    (Eventually.of_forall (fun n => (abs_le.mp (e n)).2))

theorem lossIdentity (d : ℕ) {n : ℕ} (pos : 0 < b n) (hn : b n < n) :
    ((M n d:ℝ)-M (rest b n) d)/((b n:ℝ)*(n:ℝ)^(d+1)) =
    volumeZ (d-2)*geometric (d+2) ((rest b n:ℝ)/n) +
    (dev d n - dev d (rest b n)*((rest b n:ℝ)/n)^(d+1))/(b n:ℝ) := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have bp : (0:ℝ)<b n := by exact_mod_cast pos
  have rp : (0:ℝ)<rest b n := by exact_mod_cast (show 0<rest b n by unfold rest;omega)
  rw [←geomLoss (d+1) pos hn.le,div_pow]
  unfold dev
  field_simp
  ring

/-- Uniform in the choice of the block. The order may grow or stay bounded. -/
theorem loss (hd : 3 ≤ d) (h : small b) (pos : ∀ᶠ n in atTop, 0<b n) :
    Tendsto (fun n => ((M n d:ℝ)-M (rest b n) d)/((b n:ℝ)*(n:ℝ)^(d+1)))
      atTop (𝓝 (volumeZ (d-2)*((d:ℝ)+2))) := by
  have a := (second hd).sub (((second hd).comp (restTop h)).mul (powers (d+1) h))
  rw [mul_one,sub_self] at a
  have q := ((geomOne (d+2) h).const_mul (volumeZ (d-2))).add (smallDivide a b)
  rw [add_zero,Nat.cast_add,Nat.cast_ofNat] at q
  apply q.congr'
  filter_upwards [sizeRoom h,pos] with n hn bn
  exact (lossIdentity d bn (by omega)).symm

end GP.Marked
