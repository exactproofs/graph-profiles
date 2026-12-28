import DResult

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

open Filter Asymptotics
open scoped Topology

theorem facEq (i : ℕ) : fac i = i.factorial := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fac,Nat.factorial_succ,ih]

def floorVol (j t : ℕ) := ⌊(t:ℝ)*volumeZ (j+1)⌋₊

theorem floorDist (x : ℝ) (b : ℕ) : (GP.Digits.dist ⌊x⌋₊ b:ℝ) ≤ |(b:ℝ)-x|+1 := by
  unfold GP.Digits.dist
  rcases le_total ⌊x⌋₊ b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    linarith only [Nat.lt_floor_add_one x,le_abs_self ((b:ℝ)-x)]
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  rcases le_total 0 x with hx|hx
  · linarith only [Nat.floor_le hx,neg_le_abs ((b:ℝ)-x)]
  rw [Nat.floor_eq_zero.mpr (by linarith : x<1),Nat.cast_zero]
  linarith only [Nat.cast_nonneg (α:=ℝ) b,abs_nonneg ((b:ℝ)-x)]

/-- The integer, dyadic-log formulation from Counting.lean with the actual coefficient. -/
theorem formula26 (j : ℕ) : Formula26 j (floorVol j) := by
  let c := 2*fact (j+1)*|hullC j|+1
  refine ⟨⌈c⌉₊,j+3,fun n hn => ?_⟩
  obtain ⟨h,lo,hi⟩ := GP.Tri.dyadic (n:=n) (by omega)
  refine ⟨h,lo,hi,?_⟩
  have hp := fp (j+1)
  have he : (scaled j (F n (j+3)) n:ℝ) -
      ((2*fac (j+3)*n^(j+5):ℕ):ℝ)*volumeZ (j+1) =
      2*fact (j+1)*((F n (j+3):ℝ)-model (j+1) n) := by
    unfold scaled model
    rw [facEq]
    unfold fact at hp ⊢
    push_cast
    field_simp
    ring
  have hs : (1:ℝ) ≤ (n:ℝ)^(j+3)*((h:ℝ)+1) := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (show 1≤n by omega)))
      (by simp)
  have bound := mul_le_mul_of_nonneg_left ((hullError j hn hi).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (show 0≤2*fact (j+1) by positivity)
  rw [←Nat.cast_le (α:=ℝ)]
  apply (floorDist _ _).trans
  rw [he,abs_mul,abs_of_pos (show 0<2*fact (j+1) by positivity)]
  push_cast
  rw [mul_assoc (↑⌈c⌉₊:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity))
  unfold c
  linarith only [bound,hs]

theorem integerPairs (j : ℕ) :
    AtMost (fun n => GP.Digits.dist (mainTerm j (floorVol j) n) (scaled j (M n (j+3)) n))
      (rate j) := twoTermsFromRows (rowInputs j) (formula26 j)

theorem powerSmall (d : ℕ) (hd : 5≤d) :
    (fun n : ℕ => (n:ℝ)^((d:ℝ)+1-1/((d:ℝ)-1))) =o[atTop]
      (fun n => (n:ℝ)^(d+1)) := by
  have p : (5:ℝ)≤d := by exact_mod_cast hd
  have q : 0<(d:ℝ)-1 := by linarith
  have a : 1/((d:ℝ)-1)≤1 := (div_le_one q).mpr (by linarith)
  apply (isLittleO_iff_tendsto _).mpr
  · have z := (tendsto_rpow_neg_atTop (by positivity : 0<1/((d:ℝ)-1))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply z.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    simp only [Function.comp_apply]
    rw [←Real.rpow_natCast (n:ℝ) (d+1),Nat.cast_succ,←Real.rpow_sub h]
    congr 1
    ring
  intro n hn
  have z : (n:ℝ)=0 := by by_contra hn'; exact pow_ne_zero _ hn' hn
  rw [z,Real.zero_rpow (by linarith)]

/-- Direct extraction of the signed coefficient of the second term. -/
theorem secondLimit (d : ℕ) (hd : 5≤d) :
    Tendsto (fun n : ℕ => ((M n d:ℝ) - volumeZ (d-2)*(n:ℝ)^(d+2))/(n:ℝ)^(d+1))
      atTop (𝓝 (-(((d:ℝ)-2)/(2*(d.factorial:ℝ))))) := by
  have h := ((pairs d hd).trans_isLittleO (powerSmall d hd)).tendsto_div_nhds_zero
  have r := h.sub (tendsto_const_nhds (x:=((d:ℝ)-2)/(2*(d.factorial:ℝ))))
  rw [zero_sub] at r
  apply r.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have t : (0:ℝ)<d.factorial := by exact_mod_cast Nat.factorial_pos d
  field_simp
  ring
end GP.All

#check GP.All.secondLimit
#check GP.All.formula26
#print axioms GP.All.formula26
#print axioms GP.All.integerPairs
#print axioms GP.All.powerSmall
#print axioms GP.All.secondLimit
