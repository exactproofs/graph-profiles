import QBase
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def u (i : ℕ) : ℝ := 1/((i:ℝ)+1)
def start (n : ℝ) (i : ℕ) := (1-u i)*n^2/2
def stop (n : ℝ) (i : ℕ) := n/(1+u i)
def edge (n : ℝ) (i : ℕ) (t : ℝ) := n*t-(1+u i)*t^2/2
def amp (k : Bool) (x : ℝ) := if k then (1-x)*(1-2*x) else 1-x
def g (k : Bool) (n : ℝ) (i : ℕ) (t : ℝ) := amp k (u i) *
  if k then (4*n*t^3-3*(1+u i)*t^4) else (3*n*t^2-2*(1+u i)*t^3)
def slope (k : Bool) (i : ℕ) (t : ℝ) := amp k (u i) *
  if k then 12*t^2 else 6*t
def J (k : Bool) (n : ℝ) (i : ℕ) (t : ℝ) := amp k (u i) *
  if k then (-n^2*t^4+7*n*(1+u i)/5*t^5-(1+u i)^2/2*t^6)
       else (-n^2*t^3+5*n*(1+u i)/4*t^4-2*(1+u i)^2/5*t^5)
def d (k : Bool) : ℕ := if k then 4 else 3
def pw (k : Bool) (n : ℝ) := if k then n^2 else n
theorem up (i : ℕ) : 0 < u i := by unfold u; positivity
theorem uq (i : ℕ) : u i ≤ 1 := by
  unfold u;apply div_le_one_of_le₀ <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
theorem ampRange (k : Bool) (i : ℕ) : 0 ≤ amp k (u i) ∧ amp k (u i) ≤ 1 := by
  have a := up i
  have b := uq i
  cases k
  · simp [amp];constructor <;> linarith
  cases i with
  | zero => norm_num [amp,u]
  | succ i =>
    have h : u (i+1) ≤ 1/2 := by
      unfold u;push_cast;exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) i)])
    simp only [amp,if_true]
    constructor
    · exact mul_nonneg (by linarith) (by linarith)
    nlinarith
theorem dEdge (n : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (edge n i) (n-(1+u i)*t) t := by
  unfold edge
  convert ((hasDerivAt_id' t).const_mul n).sub
    (((hasDerivAt_id' t).pow 2).const_mul (1+u i) |>.div_const 2) using 1
  norm_num;ring

theorem dg (k : Bool) (n : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (g k n i) (slope k i t*(n-(1+u i)*t)) t := by
  have h := hasDerivAt_id' t
  cases k
  · unfold g
    convert (((h.pow 2).const_mul (3*n)).sub
      ((h.pow 3).const_mul (2*(1+u i)))).const_mul (amp false (u i)) using 1
    norm_num [slope];ring
  · unfold g
    convert (((h.pow 3).const_mul (4*n)).sub
      ((h.pow 4).const_mul (3*(1+u i)))).const_mul (amp true (u i)) using 1
    norm_num [slope];ring

theorem dJ (k : Bool) (n : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (J k n i) (g k n i t*((1+u i)*t-n)) t := by
  have h := hasDerivAt_id' t
  cases k
  · unfold J
    convert ((((h.pow 3).const_mul (-n^2)).add ((h.pow 4).const_mul (5*n*(1+u i)/4))).sub
      ((h.pow 5).const_mul (2*(1+u i)^2/5))).const_mul (amp false (u i)) using 1
    norm_num [g];ring
  · unfold J
    convert ((((h.pow 4).const_mul (-n^2)).add ((h.pow 5).const_mul (7*n*(1+u i)/5))).sub
      ((h.pow 6).const_mul ((1+u i)^2/2))).const_mul (amp true (u i)) using 1
    norm_num [g];ring

end GP.Q
