import BProfiles
import DCurve

noncomputable section
namespace GP.Marked
open GP GP.Rows
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

open Filter GP.Affine
open scoped Topology

def small (b : ℕ → ℕ) : Prop :=
  Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0)

def rest (b : ℕ → ℕ) (n : ℕ) := n - b n
variable {b : ℕ → ℕ}

theorem sizeRoom (h : small b) : ∀ᶠ n in atTop, 2 * b n < n := by
  unfold small at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with n hn np
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have := (div_lt_iff₀ p).mp (show (b n:ℝ)/n<1/2 from hn)
  exact_mod_cast (show 2*(b n:ℝ)<n by linarith)

theorem restTop (h : small b) : Tendsto (rest b) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [sizeRoom h,eventually_ge_atTop (2*m)] with n hn hp
  unfold rest
  omega

theorem restOne (h : small b) :
    Tendsto (fun n => (rest b n:ℝ)/n) atTop (𝓝 1) := by
  unfold small at h
  have e := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards [sizeRoom h] with n hn
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold rest
  rw [Nat.cast_sub (by omega : b n≤n),sub_div,div_self p.ne']

theorem volumePositive {d : ℕ} (hd : 3≤d) : 0 < volumeZ (d-2) := by
  have p : 0 < d-2 := by omega
  have q : 0 ≤ expandZ Z (d-2) 2 := by
    rw [←(zetaProduct (d-2) 2 (by decide)).tsum_eq]
    exact tsum_nonneg (fun i => mul_nonneg (sq_nonneg _) (GP.All.ampRange _ i).1)
  unfold volumeZ
  positivity

theorem powers (p : ℕ) (h : small b) :
    Tendsto (fun n => ((rest b n:ℝ)/n)^p) atTop (𝓝 1) := by
  simpa only [one_pow] using (restOne h).pow p

def geometric (p : ℕ) (x : ℝ) := ∑ i ∈ Finset.range p, x^i

theorem geomOne (p : ℕ) (h : small b) :
    Tendsto (fun n => geometric p ((rest b n:ℝ)/n)) atTop (𝓝 (p:ℝ)) := by
  have q := tendsto_finset_sum (f:=fun i n => ((rest b n:ℝ)/n)^i)
    (a:=fun _ => (1:ℝ)) (Finset.range p) (fun i _ => powers i h)
  simpa [geometric] using q

theorem geomLoss (p : ℕ) {n : ℕ} (pos : 0<b n) (hn : b n≤n) :
    ((n:ℝ)^(p+1) - (rest b n:ℝ)^(p+1)) / ((b n:ℝ)*(n:ℝ)^p) =
    geometric (p+1) ((rest b n:ℝ)/n) := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have bp : (0:ℝ)<b n := by exact_mod_cast pos
  have eq := geom_sum₂_mul ((rest b n:ℝ)/n) 1 (p+1)
  simp only [one_pow,mul_one] at eq
  change geometric (p+1) ((rest b n:ℝ)/n) * ((rest b n:ℝ)/n-1) =
    ((rest b n:ℝ)/n)^(p+1)-1 at eq
  have d : (rest b n:ℝ)/n-1 = -((b n:ℝ)/n) := by
    rw [rest,Nat.cast_sub hn,sub_div,div_self np.ne']
    ring
  rw [d,div_pow] at eq
  field_simp at eq ⊢
  apply (mul_left_inj' np.ne').mp
  rw [pow_succ (n:ℝ) p] at eq ⊢
  linarith only [eq]

end GP.Marked
