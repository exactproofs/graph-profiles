import QReal

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


open Filter Asymptotics

theorem holes3 :
    (fun n : ℕ => (H n 3:ℝ)) =O[atTop] (fun n => (n:ℝ)^(11/3:ℝ)) := by
  rw [show (11/3:ℝ)=↑(3:ℕ)+2/3 by norm_num]
  exact radical 3 GP.Tri.allTriangles (by intro n _;rw [abs_of_nonneg (by positivity)];linarith)

theorem pairs3 :
    (fun n : ℕ => (M n 3:ℝ)-(v3*(n:ℝ)^5-(n:ℝ)^4/12)) =O[atTop]
      (fun n => (n:ℝ)^(11/3:ℝ)) := by
  rw [show (11/3:ℝ)=↑(3:ℕ)+2/3 by norm_num]
  exact radical 3 GP.Tri.allTrianglePairs (fun n _ => approx3 n _)

theorem holes4 :
    (fun n : ℕ => (H n 4:ℝ)) =O[atTop] (fun n => (n:ℝ)^(14/3:ℝ)) := by
  rw [show (14/3:ℝ)=↑(4:ℕ)+2/3 by norm_num]
  exact radical 4 allFours (by intro n _;rw [abs_of_nonneg (by positivity)];linarith)

theorem pairs4 :
    (fun n : ℕ => (M n 4:ℝ)-(v4*(n:ℝ)^6-(n:ℝ)^5/24)) =O[atTop]
      (fun n => (n:ℝ)^(14/3:ℝ)) := by
  rw [show (14/3:ℝ)=↑(4:ℕ)+2/3 by norm_num]
  exact radical 4 allFourPairs (fun n _ => approx4 n _)

theorem hulls3 :
    (fun n : ℕ => (F n 3:ℝ)-(v3*(n:ℝ)^5-(n:ℝ)^4/12)) =O[atTop] (fun n => (n:ℝ)^3) := by
  apply isBigO_iff.mpr
  refine ⟨101,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(n:ℝ)^3)]
  have a : (GP.Digits.dist (GP.Tri.volume (12*n^5)) (12*F n 3+n^4):ℝ) ≤ 100*(n:ℝ)^3 := by
    exact_mod_cast GP.Tri.hullError hn
  have b : (1:ℝ)≤(n:ℝ)^3 := by exact_mod_cast (show 1≤n^3 from Nat.pow_pos (by omega))
  linarith only [a,b,approx3 n (F n 3)]

theorem hulls4 :
    (fun n : ℕ => (F n 4:ℝ)-(v4*(n:ℝ)^6-(n:ℝ)^5/24)) =O[atTop]
      (fun n => (n:ℝ)^4*Real.log n) := by
  apply isBigO_iff.mpr
  refine ⟨60/Real.log 2,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  obtain ⟨h,lo,hi⟩ := GP.Tri.dyadic (n:=n) (by omega)
  have f := abs_le.mp (asym4 hn hi)
  have l : (2:ℝ)^h ≤ n := by exact_mod_cast lo
  have a : (2:ℝ)≤n := by exact_mod_cast hn
  have m := Real.log_le_log (by positivity) l
  rw [Real.log_pow] at m
  have t := Real.log_le_log (by norm_num) a
  have p := Real.log_pos (by norm_num : (1:ℝ)<2)
  have q : 0≤Real.log (n:ℝ) := p.le.trans t
  have c := mul_le_mul_of_nonneg_left (add_le_add m t) (show (0:ℝ)≤(n:ℝ)^4 by positivity)
  have b : |(F n 4:ℝ)-(v4*(n:ℝ)^6-(n:ℝ)^5/24)| ≤ 30*(n:ℝ)^4*((h:ℝ)+1) :=
    abs_le.mpr ⟨by linarith only [f.1],by linarith only [f.2]⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(n:ℝ)^4*Real.log n)]
  apply b.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ p).mpr
  linarith only [c]
end GP.Q
