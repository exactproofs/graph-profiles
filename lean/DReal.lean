import DHull

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


open Filter Asymptotics
def power (j : ℕ) : ℝ := ((j:ℝ)+3)+((j:ℝ)+1)/(j+2)
def leadC (j : ℕ) := 4+(2:ℝ)^(j+1)

theorem rootPower (n m : ℕ) (hn : 1≤n) :
    (root n (m+1):ℝ)^m ≤ (2:ℝ)^m*(n:ℝ)^((m:ℝ)/(m+1)) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have bd : (root n (m+1):ℝ)^(m+1)≤(2:ℝ)^(m+1)*n := by
    exact_mod_cast (rootBounds n (m+1) hn (by omega)).2
  have h := Real.rpow_le_rpow (by positivity) bd (by positivity : (0:ℝ)≤(m:ℝ)/(m+1))
  have id (a : ℝ) (p : 0≤a) : (a^(m+1))^((m:ℝ)/(m+1))=a^m := by
    rw [←Real.rpow_natCast_mul p,Nat.cast_succ,mul_div_cancel₀ _ (by positivity : (m:ℝ)+1≠0),
      Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity) hp.le,id _ (by positivity),id _ (by positivity)] at h
  exact h

theorem rateReal (j n : ℕ) (hj : 1≤j) (hn : 1≤n) :
    (rate j n:ℝ) ≤ leadC j*(n:ℝ)^power j := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have lo : (1:ℝ)≤n := by exact_mod_cast hn
  have l : (1:ℝ)≤j := by exact_mod_cast hj
  have a : (root n 3:ℝ)^2≤4*(n:ℝ)^(2/3:ℝ) := by
    convert rootPower n 2 hn using 1;norm_num
  have p := Real.rpow_le_rpow_of_exponent_le lo
    (show (2/3:ℝ)≤((j:ℝ)+1)/(j+2) by rw [le_div_iff₀ (by positivity)];linarith)
  have b : (root n (j+2):ℝ)^(j+1)≤(2:ℝ)^(j+1)*(n:ℝ)^(((j:ℝ)+1)/(j+2)) := by
    have := rootPower n (j+1) hn
    rw [Nat.cast_succ,show (j:ℝ)+1+1=j+2 by ring] at this
    exact this
  have e := add_le_add (a.trans (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ)≤4))) b
  unfold rate GP.Digits.scale power leadC
  push_cast
  rw [Real.rpow_add hp,show (j:ℝ)+3=↑(j+3:ℕ) by push_cast;rfl,Real.rpow_natCast]
  rw [←pow_two]
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0≤(n:ℝ)^(j+3))).trans_eq (by ring)

theorem hullReal (j : ℕ) {n : ℕ} (hn : j+3≤n) :
    |(F n (j+3):ℝ)-model (j+1) n| ≤ |hullC j| *3*(rate j n:ℝ) := by
  obtain ⟨h,lo,hi⟩ := GP.Tri.dyadic (n:=n) (by omega)
  have z := hullError j hn hi
  have p := (rootSpec n 3 (by omega) (by decide)).1
  have m := Nat.mul_le_mul_right (root n 3) p
  rw [Nat.one_mul] at m
  have q := logTiny (n:=n) (by omega) lo
  have t : n^(j+3)*(h+1)≤3*rate j n := by
    unfold rate GP.Digits.scale
    rw [Nat.mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (by omega)
  have c : (n:ℝ)^(j+3)*((h:ℝ)+1)≤3*(rate j n:ℝ) := by exact_mod_cast t
  apply z.trans
  rw [mul_assoc |hullC j|]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left c (abs_nonneg _))

theorem hullO (j : ℕ) :
    (fun n : ℕ => (F n (j+3):ℝ)-model (j+1) n) =O[atTop]
      (fun n => (n:ℝ)^(j+3)*Real.log n) := by
  apply isBigO_iff.mpr
  refine ⟨|hullC j| *2/Real.log 2,?_⟩
  filter_upwards [eventually_ge_atTop (j+3)] with n hn
  obtain ⟨h,lo,hi⟩ := GP.Tri.dyadic (n:=n) (by omega)
  have f := hullError j hn hi
  have l : (2:ℝ)^h ≤ n := by exact_mod_cast lo
  have a : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have m := Real.log_le_log (by positivity) l
  rw [Real.log_pow] at m
  have t := Real.log_le_log (by positivity) a
  have p := Real.log_pos (by norm_num : (1:ℝ)<2)
  have q : 0≤Real.log (n:ℝ) := p.le.trans t
  have c := mul_le_mul_of_nonneg_left (add_le_add m t) (show 0≤|hullC j| * (n:ℝ)^(j+3) by positivity)
  have b := f.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(n:ℝ)^(j+3)*Real.log n)]
  apply b.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ p).mpr
  linarith only [c]
end GP.All
