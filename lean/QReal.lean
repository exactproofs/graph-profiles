import QResult

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


open Asymptotics Filter

theorem cubeScale (d n : ℕ) (hn : 1≤n) :
    ((n^d*(root n 3*root n 3):ℕ):ℝ) ≤ 4*(n:ℝ)^((d:ℝ)+2/3) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have bd : (root n 3:ℝ)^3≤(2:ℝ)^3*n := by exact_mod_cast (rootBounds n 3 hn (by decide)).2
  have h := Real.rpow_le_rpow (by positivity) bd (by norm_num : (0:ℝ)≤2/3)
  have id (a : ℝ) (p : 0≤a) : (a^3)^(2/3:ℝ)=a^2 := by
    rw [←Real.rpow_natCast_mul p,show (↑(3:ℕ):ℝ)*(2/3)=↑(2:ℕ) by norm_num,Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity) hp.le,id _ (by positivity),id _ (by positivity)] at h
  rw [Real.rpow_add hp,Real.rpow_natCast]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ)≤(n:ℝ)^d by positivity)]

theorem radical {f : ℕ → ℝ} {a : ℕ → ℕ} (d : ℕ)
    (h : AtMost a (fun n => n^d*(root n 3*root n 3)))
    (e : ∀ n : ℕ, 1≤n → |f n|≤(a n:ℝ)+1) :
    f =O[atTop] (fun n : ℕ => (n:ℝ)^((d:ℝ)+2/3)) := by
  obtain ⟨C,N,b⟩ := h
  apply isBigO_iff.mpr
  refine ⟨((C:ℝ)+1)*4,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  have p : 1≤n := by omega
  have t := (rootSpec n 3 p (by decide)).1
  let R := n^d*(root n 3*root n 3)
  have lo : (1:ℝ)≤R := by exact_mod_cast (show 1≤R from Nat.mul_pos (Nat.pow_pos p) (Nat.mul_pos t t))
  have hi : (a n:ℝ)≤C*(R:ℝ) := by exact_mod_cast b n (by omega)
  have u := mul_le_mul_of_nonneg_left (cubeScale d n p) (show (0:ℝ)≤(C:ℝ)+1 by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  unfold R at hi lo
  linarith only [hi,lo,u,e n p]

theorem nearFloor {x : ℝ} {a b : ℕ} (p : 0≤x) (ha : a=⌊x⌋₊) :
    |(b:ℝ)-x| ≤ (GP.Digits.dist a b:ℝ)+1 := by
  have l : (a:ℝ)≤x := ha.symm ▸ Nat.floor_le p
  have g : x < (a:ℝ)+1 := by rw [ha];exact Nat.lt_floor_add_one _
  have f : (a:ℝ)≤b+(GP.Digits.dist a b:ℝ) := by
    exact_mod_cast (show a≤b+GP.Digits.dist a b by unfold GP.Digits.dist;omega)
  have r : (b:ℝ)≤a+(GP.Digits.dist a b:ℝ) := by
    exact_mod_cast (show b≤a+GP.Digits.dist a b by unfold GP.Digits.dist;omega)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem nonneg3 : 0≤v3 := by
  have t := (below3 _ _).mp (GP.Tri.volumeSpec 1).1
  simpa using (Nat.cast_nonneg _).trans t

theorem approx3 (n a : ℕ) :
    |(a:ℝ)-(v3*(n:ℝ)^5-(n:ℝ)^4/12)| ≤
      (GP.Digits.dist (GP.Tri.volume (12*n^5)) (12*a+n^4):ℝ)+1 := by
  have h := nearFloor (x:=((12*n^5:ℕ):ℝ)*v3) (b:=12*a+n^4) (mul_nonneg (by positivity) nonneg3)
    (volume3 _)
  push_cast at h
  have p := Nat.cast_nonneg (α:=ℝ) (GP.Digits.dist (GP.Tri.volume (12*n^5)) (12*a+n^4))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,p],by linarith only [(abs_le.mp h).2,p]⟩

theorem approx4 (n a : ℕ) :
    |(a:ℝ)-(v4*(n:ℝ)^6-(n:ℝ)^5/24)| ≤
      (GP.Digits.dist (volume4 (48*n^6)) (48*a+2*n^5):ℝ)+1 := by
  have h := nearFloor (x:=((48*n^6:ℕ):ℝ)*v4) (a:=volume4 (48*n^6)) (b:=48*a+2*n^5)
    (mul_nonneg (by positivity) nonneg4) rfl
  push_cast at h
  have p := Nat.cast_nonneg (α:=ℝ) (GP.Digits.dist (volume4 (48*n^6)) (48*a+2*n^5))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,p],by linarith only [(abs_le.mp h).2,p]⟩
end GP.Q
