import DPoly
import DRows

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


def scaleH (k : ℕ) := ((k:ℝ)+4)*fact k
def model (k n : ℕ) : ℝ :=
  volumeZ k*(n:ℝ)^(k+4) - (k:ℝ)*(n:ℝ)^(k+3)/(2*fact k)
def residue (j n : ℕ) := rows j n (B n 2)+(n:ℝ)^(j+4)/2-integral (j+1)*(n:ℝ)^(j+5)

theorem scalePos (k : ℕ) : 0<scaleH k := mul_pos (by positivity) (fp k)
theorem mainIdentity (k : ℕ) :
    scaleH k*volumeZ k=1-((k:ℝ)+4)*integral k := by
  rw [←areaAlgebra,scaleH]
  change ((k:ℝ)+4)*fact k*(_/(2*fact k))=_
  have h := fp k
  unfold integral
  field_simp
  ring

theorem upperExact (j n : ℕ) :
    scaleH (j+1)*((j:ℝ)+4)*(B (n+1) (j+5):ℝ)=fallingB (j+3) n := by
  unfold scaleH fact fallingB
  rw [Nat.factorial_succ (j+4),Nat.factorial_succ (j+3)]
  push_cast
  ring

theorem separateError (j : ℕ) {n : ℕ} (hn : 2≤n) :
    scaleH (j+1)*((F n (j+3):ℝ)-model (j+1) n)=
    remB (j+3) n + scaleH (j+1)*((B n 2:ℝ)+1) - ((j:ℝ)+5)*residue j n := by
  have a : (F n (j+3):ℝ)+(sum (bottom j n) (B n 2):ℝ)=
      ((j:ℝ)+4)*B (n+1) (j+5)+B n 2+1 := by exact_mod_cast widths j hn
  have y := upperExact j n
  have z := mainIdentity (j+1)
  have f := fp (j+1)
  have t : scaleH (j+1)*((↑(j+1:ℕ):ℝ)*(n:ℝ)^((j+1)+3)/(2*fact (j+1)))=
      ((j:ℝ)+5)*((j:ℝ)+1)*(n:ℝ)^(j+4)/2 := by
    unfold scaleH;push_cast;field_simp;ring
  unfold model remB residue rows eta
  rw [mul_sub,mul_sub,t,←mul_assoc (scaleH (j+1)) (volumeZ _),z,←y]
  push_cast
  unfold scaleH
  push_cast
  linear_combination (((j:ℝ)+5)*fact (j+1))*a

def hullC (j : ℕ) := (|Cbin (j+3)|+2*scaleH (j+1)+((j:ℝ)+5)*|L (j+1)|)/scaleH (j+1)

theorem hullError (j : ℕ) {n h : ℕ} (hn : j+3≤n) (hi : n<2^(h+1)) :
    |(F n (j+3):ℝ)-model (j+1) n| ≤ hullC j * ((n:ℝ)^(j+3)*((h:ℝ)+1)) := by
  have np := Nat.cast_nonneg (α:=ℝ) n
  have zp := scalePos (j+1)
  have wp : 0≤(n:ℝ)^(j+3)*((h:ℝ)+1) := by positivity
  have a : (n:ℝ)^(j+3) ≤ (n:ℝ)^(j+3)*((h:ℝ)+1) := by
    nlinarith only [mul_nonneg (show 0≤(n:ℝ)^(j+3) by positivity) (Nat.cast_nonneg (α:=ℝ) h)]
  have b : |remB (j+3) n|≤|Cbin (j+3)| *((n:ℝ)^(j+3)*((h:ℝ)+1)) :=
    (binBound _ _ hn).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left a (abs_nonneg _)))
  have cap : (B n 2:ℝ)+1≤2*((n:ℝ)^(j+3)*((h:ℝ)+1)) := by
    have t : (2:ℝ)*B n 2+n=(n:ℝ)*n := by exact_mod_cast tri n
    have m : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have pw := pow_le_pow_right₀ m (show 2≤j+3 by omega)
    nlinarith
  have fee := mul_le_mul_of_nonneg_left cap zp.le
  have e : |residue j n| ≤ L (j+1)*(n:ℝ)^(j+3)*((h:ℝ)+1) := integralError j (by omega) hi
  rw [mul_assoc] at e
  have r := mul_le_mul_of_nonneg_left
    (e.trans (mul_le_mul_of_nonneg_right (le_abs_self _) wp)) (show (0:ℝ)≤(j:ℝ)+5 by positivity)
  unfold hullC
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ zp).mpr
  rw [mul_comm _ (scaleH _),←show ∀ x : ℝ, |scaleH (j+1)*x|=scaleH (j+1)*|x| from fun x => by rw [abs_mul,abs_of_pos zp],separateError j (by omega : 2≤n)]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add _ _) le_rfl).trans
  rw [abs_mul,abs_of_pos zp,abs_of_nonneg (by positivity : 0≤(B n 2:ℝ)+1),
    abs_mul,abs_of_nonneg (by positivity : 0≤(j:ℝ)+5)]
  linarith only [b,fee,r]
end GP.All
