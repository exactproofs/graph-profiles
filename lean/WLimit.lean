import WObstruction
import BSmall
noncomputable section
namespace GP.Window
open GP.Rows GP.Marked GP.Affine Filter
open scoped Topology
set_option maxHeartbeats 600000
variable {d : ℕ} {r T : ℕ → ℕ}
def shareW (d : ℕ) (r T : ℕ → ℕ) (n : ℕ) := ((W (r n) (T n) n d).card:ℝ) / M n d

def slice (δ : ℝ) (n : ℕ) := ⌊δ * n⌋₊

theorem portion {δ : ℝ} (hd : 3≤d) (p : 0<δ)
    (lead : Tendsto (fun n : ℕ => (M n d:ℝ)/(n:ℝ)^(d+2)) atTop (𝓝 (volumeZ (d-2)))) :
    Tendsto (fun n : ℕ => (M (slice δ n) d:ℝ)/M n d) atTop (𝓝 (δ^(d+2))) := by
  have v := volumePositive hd
  have top : Tendsto (slice δ) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop p)
  have f : Tendsto (fun n : ℕ => (slice δ n:ℝ)/n) atTop (𝓝 δ) :=
    (tendsto_nat_floor_mul_div_atTop p.le).comp tendsto_natCast_atTop_atTop
  have t := ((lead.comp top).mul (f.pow (d+2))).div lead v.ne'
  rw [mul_comm, mul_div_cancel_right₀ _ v.ne'] at t
  apply t.congr'
  filter_upwards [top.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)] with n a b
  simp only [Pi.div_apply,Function.comp_apply]
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ (by positivity)),div_div_div_cancel_right₀]
  positivity

theorem necessary (hd : 3≤d)
    (lead : Tendsto (fun n : ℕ => (M n d:ℝ)/(n:ℝ)^(d+2)) atTop (𝓝 (volumeZ (d-2))))
    (h : Tendsto (shareW d r T) atTop (𝓝 1)) :
    GP.Marked.small (fun n => r n + T n) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (by positivity))
  intro ε he
  let δ : ℝ := min 1 (ε^2/12)
  have p : 0<δ := by unfold δ; positivity
  have tiny : 6*δ ≤ ε^2/2 := by linarith [show δ≤ε^2/12 from min_le_right _ _]
  have hi := h.add (portion hd p lead)
  have great := hi.eventually (lt_mem_nhds (show (1:ℝ)<1+δ^(d+2) by
    exact lt_add_of_pos_right _ (pow_pos p _)))
  have tiny' := (tendsto_one_div_atTop_nhds_zero_nat).eventually
    (gt_mem_nhds (show (0:ℝ)<ε^2/8 by positivity))
  filter_upwards [great,tiny',eventually_gt_atTop (0:ℕ)] with n a b np
  have pn : (0:ℝ)<n := by positivity
  have j : (slice δ n:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
  have k : slice δ n ≤ n := by
    exact_mod_cast j.trans (mul_le_of_le_one_left pn.le (min_le_left _ _))
  have many : M n d < (W (r n) (T n) n d).card + M (slice δ n) d := by
    change 1 < ((W (r n) (T n) n d).card:ℝ)/M n d + (M (slice δ n) d:ℝ)/M n d at a
    by_cases q : M n d=0
    · norm_num [q] at a
    rw [←add_div,lt_div_iff₀ (by positivity),one_mul] at a
    exact_mod_cast a
  have l : ((r n:ℝ)+T n)*((r n:ℝ)+T n) ≤ 6*(slice δ n:ℝ)*n + 4*(n:ℝ) := by
    exact_mod_cast pressure (by omega : 1≤d) k many
  have s : 6*(slice δ n:ℝ) ≤ ε^2/2*n := by
    linarith [mul_le_mul_of_nonneg_right tiny pn.le]
  have j' := (div_lt_iff₀ pn).mp (show 1/(n:ℝ)<ε^2/8 from b)
  rw [div_lt_iff₀ pn,Nat.cast_add]
  have sq : ((r n:ℝ)+T n)^2 < (ε*n)^2 := by
    linarith [mul_le_mul_of_nonneg_right s pn.le,mul_lt_mul_of_pos_right j' pn]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) sq

theorem reserveSmall (h : GP.Marked.small (fun n => r n + T n)) :
    GP.Marked.small (fun n => r n + T n + 3) := by
  have e := Tendsto.add h (tendsto_one_div_atTop_nhds_zero_nat |>.const_mul 3)
  simpa only [GP.Marked.small,Nat.cast_add,Nat.cast_ofNat,add_div,←mul_div_assoc,mul_one,
    mul_zero,add_zero] using e
end GP.Window
