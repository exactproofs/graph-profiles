import OrdinaryCounts
import QStatements
import DExtra

/- All orders use one profile region, one volume, and ordinary finite graphs. -/
noncomputable section
namespace GP.Joint
open Asymptotics Filter MeasureTheory
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem v3_eq : Q.v3 = Affine.volumeZ 1 := by
  rw [Affine.volume3]
  unfold Q.v3 Q.Z Affine.Z
  ring

theorem v4_eq : Q.v4 = Affine.volumeZ 2 := by
  rw [Affine.volume4]
  rfl

/-- The measured region uses binomial densities, the count uses integer pairs. -/
def coefficient (d : ℕ) :=
  (volume (Profiles.profiles d)).toReal / (2 * (d.factorial : ℝ))

theorem coefficient_eq (d : ℕ) (hd : 3 ≤ d) :
    coefficient d = Affine.volumeZ (d-2) := Profiles.profile_area d hd

theorem third : coefficient 3 = Q.v3 := (coefficient_eq 3 (by decide)).trans v3_eq.symm
theorem fourth : coefficient 4 = Q.v4 := (coefficient_eq 4 (by decide)).trans v4_eq.symm

def exponent (d : ℕ) : ℝ :=
  (d:ℝ) + 1 - min (1/3:ℝ) (1/((d:ℝ)-1))

theorem exponent_large {d : ℕ} (h : 5 ≤ d) :
    exponent d = (d:ℝ)+1-1/((d:ℝ)-1) := by
  have p : (5:ℝ) ≤ d := by exact_mod_cast h
  have q : 1/((d:ℝ)-1) ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [exponent,min_eq_right q]

/-- The discrete theorem with the geometric coefficient at every fixed order. -/
theorem pairs (d : ℕ) (hd : 3 ≤ d) :
    (fun n : ℕ => (Rows.M n d:ℝ) -
      (coefficient d*(n:ℝ)^(d+2) - ((d:ℝ)-2)*(n:ℝ)^(d+1)/(2*(d.factorial:ℝ))))
    =O[atTop] (fun n => (n:ℝ)^(exponent d)) := by
  rcases (show d = 3 ∨ d = 4 ∨ 5 ≤ d by omega) with rfl | rfl | h
  · have a : exponent 3 = 11/3 := by norm_num [exponent,min_def]
    have b : ∀ n : ℕ, (((3:ℕ):ℝ)-2)*(n:ℝ)^(3+1:ℕ)/(2*((3:ℕ).factorial:ℝ))=(n:ℝ)^4/12 := by
      intro n
      norm_num [Nat.factorial]
    simp_rw [third, a, b]
    exact Q.pairs3
  · have a : exponent 4 = 14/3 := by norm_num [exponent,min_def]
    have b : ∀ n : ℕ, (((4:ℕ):ℝ)-2)*(n:ℝ)^(4+1:ℕ)/(2*((4:ℕ).factorial:ℝ)) =
        (n:ℝ)^5/24 := by
      intro n
      norm_num [Nat.factorial]
      ring
    simp_rw [fourth, a, b]
    exact Q.pairs4
  · rw [coefficient_eq d hd,exponent_large h]
    exact All.pairs d h

/-- (18) for the actual range of ordinary pairs. No free volume parameter. -/
theorem area_count (d : ℕ) (hd : 3 ≤ d) :
    (fun n : ℕ => ((attained n d).ncard:ℝ) -
      ((volume (Profiles.profiles d)).toReal / (2*(d.factorial:ℝ)) * (n:ℝ)^(d+2)
       - ((d:ℝ)-2)*(n:ℝ)^(d+1)/(2*(d.factorial:ℝ))))
    =O[atTop] (fun n => (n:ℝ)^((d:ℝ)+1-min (1/3:ℝ) (1/((d:ℝ)-1)))) := by
  simp_rw [count_eq]
  exact pairs d hd

theorem rate_small (d : ℕ) (hd : 3 ≤ d) :
    (fun n : ℕ => (n:ℝ)^(exponent d)) =o[atTop] (fun n => (n:ℝ)^(d+1)) := by
  have p : (3:ℝ) ≤ d := by exact_mod_cast hd
  have q : 0 < (d:ℝ)-1 := by linarith
  let δ := min (1/3:ℝ) (1/((d:ℝ)-1))
  have a : 0 < δ := lt_min (by norm_num) (by positivity)
  have b : δ ≤ 1/3 := min_le_left _ _
  apply (isLittleO_iff_tendsto _).mpr
  · have z := (tendsto_rpow_neg_atTop a).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply z.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    simp only [Function.comp_apply]
    rw [←Real.rpow_natCast (n:ℝ) (d+1),Nat.cast_succ,←Real.rpow_sub h]
    change (n:ℝ)^(-δ) = (n:ℝ)^((d:ℝ)+1-δ-((d:ℝ)+1))
    congr 1
    ring
  intro n hn
  have z : (n:ℝ)=0 := by by_contra hn'; exact pow_ne_zero _ hn' hn
  have e : exponent d ≠ 0 := by change (d:ℝ)+1-δ ≠ 0; linarith
  rw [z,Real.zero_rpow e]

theorem second_limit (d : ℕ) (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ => (((attained n d).ncard:ℝ) -
      coefficient d*(n:ℝ)^(d+2))/(n:ℝ)^(d+1))
      atTop (𝓝 (-(((d:ℝ)-2)/(2*(d.factorial:ℝ))))) := by
  have h := ((pairs d hd).trans_isLittleO (rate_small d hd)).tendsto_div_nhds_zero
  have r := h.sub (tendsto_const_nhds (x:=((d:ℝ)-2)/(2*(d.factorial:ℝ))))
  rw [zero_sub] at r
  apply r.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have t : (0:ℝ)<d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [count_eq]
  field_simp
  ring

/-- The normalized pair count converges to the area in power coordinates. -/
theorem leading_limit (d : ℕ) (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ => ((attained n d).ncard:ℝ)/(n:ℝ)^(d+2)) atTop
      (𝓝 ((volume (Profiles.profiles d)).toReal / (2*(d.factorial:ℝ)))) := by
  have h := (second_limit d hd).mul
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have r := h.add (tendsto_const_nhds (x:=coefficient d))
  rw [mul_zero,zero_add] at r
  apply r.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  simp only [Function.comp_apply]
  rw [pow_succ (n:ℝ) (d+1)]
  field_simp

end GP.Joint
end
#print axioms GP.Joint.v3_eq
#print axioms GP.Joint.v4_eq
#print axioms GP.Joint.coefficient_eq
#print axioms GP.Joint.third
#print axioms GP.Joint.fourth
#print axioms GP.Joint.exponent_large
#print axioms GP.Joint.pairs
#print axioms GP.Joint.area_count
#print axioms GP.Joint.rate_small
#print axioms GP.Joint.second_limit
#print axioms GP.Joint.leading_limit
#print GP.Joint.ordinaryPair
#print GP.Joint.attained
#check GP.Joint.area_count
#check GP.Joint.leading_limit
#check GP.Joint.second_limit
