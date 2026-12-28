import QHoles
import QTri
import QPoly

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def volume4 (j : ℕ) := ⌊(j:ℝ)*v4⌋₊

theorem floorBound {a b t : ℕ} {x : ℝ} (p : 0≤x) (ha : a=⌊x⌋₊) (ht : 1≤t)
    (h : |(b:ℝ)-x| ≤ 1440*t) : GP.Digits.dist a b ≤ 1441*t := by
  have l : (a:ℝ)≤x := ha.symm ▸ Nat.floor_le p
  have g : x < (a:ℝ)+1 := by rw [ha];exact Nat.lt_floor_add_one _
  have tp : (1:ℝ)≤t := by exact_mod_cast ht
  have h1 : a ≤ b+1441*t := by
    exact_mod_cast (show (a:ℝ)≤b+1441*(t:ℝ) by linarith only [tp,l,(abs_le.mp h).1])
  have h2 : b ≤ a+1441*t := by
    exact_mod_cast (show (b:ℝ)≤a+1441*(t:ℝ) by linarith only [tp,g,(abs_le.mp h).2])
  unfold GP.Digits.dist;omega

theorem formula4 : Formula26 1 volume4 := by
  refine ⟨1441,2,?_⟩
  intro n hn
  obtain ⟨h,lo,hi⟩ := GP.Tri.dyadic (n:=n) (by omega)
  refine ⟨h,lo,hi,?_⟩
  change GP.Digits.dist (volume4 (48*n^6)) (48*F n 4+2*n^5)≤1441*n^4*(h+1)
  rw [Nat.mul_assoc 1441]
  apply floorBound (x:=((48*n^6:ℕ):ℝ)*v4) (mul_nonneg (by positivity) nonneg4) rfl
    (by have : 0<n := by omega
        exact Nat.mul_pos (Nat.pow_pos this) (by omega))
  push_cast
  have r := asym4 hn hi
  convert r using 1 <;> ring_nf

theorem allFourPairs :
    AtMost (fun n => GP.Digits.dist (volume4 (48*n^6)) (48*M n 4+2*n^5))
      (fun n => n^4*(root n 3*root n 3)) := (A34 (by decide) fourCliqueInputs formula4).2

theorem explicit3 (j : ℕ) : GP.Tri.volume j =
    ⌊(j:ℝ)*((1+2*(riemannZeta 2).re-2*(riemannZeta 3).re)/120)⌋₊ := by
  simpa [Z] using volume3 j

theorem explicit4 (j : ℕ) : volume4 j =
    ⌊(j:ℝ)*((1+3*((riemannZeta 2).re-3*(riemannZeta 3).re+2*(riemannZeta 4).re))/360)⌋₊ := by
  norm_num [volume4,v4,Z]

end GP.Q
