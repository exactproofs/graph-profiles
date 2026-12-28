import DReal
import DHoles

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


open Filter Asymptotics
theorem pairsO (j : ℕ) (hj : 1≤j) :
    (fun n : ℕ => (M n (j+3):ℝ)-model (j+1) n) =O[atTop]
      (fun n => (n:ℝ)^power j) := by
  obtain ⟨C,N,g⟩ := allHoles j
  apply isBigO_iff.mpr
  refine ⟨(|hullC j| * 3+C)*leadC j,?_⟩
  filter_upwards [eventually_ge_atTop (max N (j+3))] with n hn
  have a : (H n (j+3):ℝ)≤C*(rate j n:ℝ) := by exact_mod_cast g n (by omega)
  have f : (M n (j+3):ℝ)+(H n (j+3):ℝ)=(F n (j+3):ℝ) := by exact_mod_cast exactCount n (j+3)
  have b := abs_le.mp (hullReal j (n:=n) (by omega))
  have p := Nat.cast_nonneg (α:=ℝ) (H n (j+3))
  have t := mul_le_mul_of_nonneg_left (rateReal j n hj (by omega))
    (show 0≤|hullC j| * 3+(C:ℝ) by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact abs_le.mpr ⟨by linarith only [f,b.1,a,t],by linarith only [f,b.2,p,t,a]⟩

theorem holesO (j : ℕ) (hj : 1≤j) :
    (fun n : ℕ => (H n (j+3):ℝ)) =O[atTop] (fun n => (n:ℝ)^power j) := by
  obtain ⟨C,N,g⟩ := allHoles j
  apply isBigO_iff.mpr
  refine ⟨C*leadC j,?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have a : (H n (j+3):ℝ)≤C*(rate j n:ℝ) := by exact_mod_cast g n (by omega)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left (rateReal j n hj (by omega)) (Nat.cast_nonneg _))

theorem powerEq (j : ℕ) :
    power j=((↑(j+3:ℕ):ℝ)+1-1/((↑(j+3:ℕ):ℝ)-1)) := by
  unfold power;push_cast
  rw [show (j:ℝ)+3-1=j+2 by ring]
  field_simp
  ring

theorem modelEq (j n : ℕ) :
    model (j+1) n=volumeZ (j+3-2)*(n:ℝ)^((j+3)+2)-
      ((↑(j+3:ℕ):ℝ)-2)*(n:ℝ)^((j+3)+1)/(2*((j+3).factorial:ℝ)) := by
  unfold model fact
  rw [show j+3-2=j+1 by omega,Nat.cast_succ,Nat.cast_add (m:=j) (n:=3),Nat.cast_ofNat,
    show (j:ℝ)+3-2=j+1 by ring]

/-- Number of holes, summed over all integer edge counts. -/
theorem holes (d : ℕ) (hd : 5≤d) :
    (fun n : ℕ => (H n d:ℝ)) =O[atTop]
      (fun n => (n:ℝ)^((d:ℝ)+1-1/((d:ℝ)-1))) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤d by omega)
  rw [Nat.add_comm 3,←powerEq]
  exact holesO j (by omega)

/-- The integer hull includes every missing count between row endpoints. -/
theorem hulls (d : ℕ) (hd : 3≤d) :
    (fun n : ℕ => (F n d:ℝ)-
      (volumeZ (d-2)*(n:ℝ)^(d+2)-((d:ℝ)-2)*(n:ℝ)^(d+1)/(2*(d.factorial:ℝ)))) =O[atTop]
      (fun n => (n:ℝ)^d*Real.log n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 3]
  simp_rw [←modelEq]
  exact hullO j

/-- Two terms for the actual number of attainable pairs, for every fixed d ≥ 5. -/
theorem pairs (d : ℕ) (hd : 5≤d) :
    (fun n : ℕ => (M n d:ℝ)-
      (volumeZ (d-2)*(n:ℝ)^(d+2)-((d:ℝ)-2)*(n:ℝ)^(d+1)/(2*(d.factorial:ℝ)))) =O[atTop]
      (fun n => (n:ℝ)^((d:ℝ)+1-1/((d:ℝ)-1))) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤d by omega)
  rw [Nat.add_comm 3,←powerEq]
  simp_rw [←modelEq]
  exact pairsO j (by omega)
end GP.All
