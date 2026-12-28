import QKnot
import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


open Filter Topology
def Z (m : ℕ) := (riemannZeta (m:ℂ)).re
theorem zSeries {m : ℕ} (hm : 1 < m) :
    HasSum (fun j => (u j)^m) (Z m) := by
  have sm := (Real.summable_one_div_nat_pow.mpr hm)
  have ss := (summable_nat_add_iff 1).mpr sm
  have t : Summable (fun j => (u j)^m) := by
    simpa [u,div_pow] using ss
  have eq : riemannZeta (m:ℂ)= ((∑' j, (u j)^m : ℝ):ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using (show (1:ℝ)<m by exact_mod_cast hm)),
      Complex.ofReal_tsum]
    apply tsum_congr; intro j
    simp [u,Complex.cpow_natCast,div_pow]
  unfold Z;rw [eq,Complex.ofReal_re];exact t.hasSum
def correction (k : Bool) :=
  if k then (Z 2-3*Z 3+2*Z 4)/5 else (Z 2-Z 3)/10
def integral (k : Bool) := main k 0-correction k
theorem remSum (k : Bool) : HasSum (fun j => rem k (u j)) (correction k) := by
  have a := zSeries (m:=2) (by decide)
  have b := zSeries (m:=3) (by decide)
  have c := zSeries (m:=4) (by decide)
  cases k
  · exact (a.sub b).div_const 10
  exact ((a.sub (b.mul_left 3)).add (c.mul_left 2)).div_const 5
theorem areaLimit (k : Bool) (n : ℝ) :
    Tendsto (knot k n) atTop (𝓝 (integral k * n^(d k+2))) := by
  have c : Continuous (main k) := by cases k <;> unfold main <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have a : Tendsto (fun j => main k (u j)) atTop (𝓝 (main k 0)) :=
    (c.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact (a.sub (remSum k).tendsto_sum_nat).mul_const _
theorem gLimit (k : Bool) (n : ℝ) :
    Tendsto (fun i => g k n i n) atTop (𝓝 (n^d k)) := by
  let f := fun x : ℝ => amp k x * if k then (4*n*n^3-3*(1+x)*n^4) else (3*n*n^2-2*(1+x)*n^3)
  have c : Continuous f := by cases k <;> unfold f amp <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have eq : n^d k=f 0 := by cases k <;> norm_num [d,f,amp] <;> ring
  rw [eq]
  exact (c.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
theorem eLimit (n : ℝ) : Tendsto (start n) atTop (𝓝 (n^2/2)) := by
  have h : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [start] using (((tendsto_const_nhds (x:=(1:ℝ))).sub h).mul_const (n^2)).div_const 2

end GP.Q
