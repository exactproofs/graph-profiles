import BLink
import BLimit

noncomputable section
namespace GP.Marked
open GP GP.Rows
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

open Filter GP.Affine
open scoped Topology
variable {d : ℕ}

theorem fixedShare (Q : ℕ → Graph) (hd : 3 ≤ d) (h : small (fun n => (Q n).size)) :
    Tendsto (fun n => ((spectrum (fixedBlock (Q n)) n d).card:ℝ)/M n d)
      atTop (𝓝 1) := by
  apply (share hd h).congr'
  filter_upwards [sizeRoom h] with n hn
  rw [countBlock (Q n) (by omega) (by omega)]
  rfl

theorem fixedLoss (Q : ℕ → Graph) (hd : 3 ≤ d) (h : small (fun n => (Q n).size))
    (p : ∀ᶠ n in atTop, 0<(Q n).size) :
    Tendsto (fun n => ((M n d:ℝ)-(spectrum (fixedBlock (Q n)) n d).card)/
      (((Q n).size:ℝ)*(n:ℝ)^(d+1))) atTop (𝓝 (volumeZ (d-2)*((d:ℝ)+2))) := by
  apply (loss hd h p).congr'
  filter_upwards [sizeRoom h] with n hn
  rw [countBlock (Q n) (by omega) (by omega)]
  rfl

theorem squeezeCount {f b : ℕ → ℕ} (hd : 3 ≤ d) (h : small b)
    (lo : ∀ᶠ n in atTop, M (n-b n) d ≤ f n)
    (hi : ∀ᶠ n in atTop, f n ≤ M n d) :
    Tendsto (fun n => (f n:ℝ)/M n d) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (share hd h) tendsto_const_nhds
  · filter_upwards [lo] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  filter_upwards [hi] with n hn
  by_cases e : M n d = 0
  · simp [e]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
end GP.Marked
