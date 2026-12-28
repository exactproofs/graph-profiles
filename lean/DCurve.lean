import WeightedCliques

noncomputable section
namespace GP.All
open GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def start (n : ℝ) (i : ℕ) := (1-u i)*n^2/2
def stop (n : ℝ) (i : ℕ) := n/(1+u i)
def edge (n : ℝ) (i : ℕ) (t : ℝ) := n*t-(1+u i)*t^2/2

def d (k : ℕ) := k+2
def fact (k : ℕ) : ℝ := ((k+2).factorial:ℝ)
def K (k : ℕ) := ((k:ℝ)+2)*(k+1)
def pw (k : ℕ) (n : ℝ) := n^k
def g (k : ℕ) (n : ℝ) (i : ℕ) (t : ℝ) := prodP k (u i) *
  (((k:ℝ)+2)*n*t^(k+1)-((k:ℝ)+1)*(1+u i)*t^(k+2))
def slope (k : ℕ) (i : ℕ) (t : ℝ) := prodP k (u i)*K k*t^k
def J (k : ℕ) (n : ℝ) (i : ℕ) (t : ℝ) := prodP k (u i) *
  (-n^2*t^(k+2)+((2*(k:ℝ)+3)*(1+u i)*n/((k:ℝ)+3))*t^(k+3)-
    (((k:ℝ)+1)*(1+u i)^2/((k:ℝ)+4))*t^(k+4))
theorem Kp (k : ℕ) : 0<K k := by unfold K;positivity
theorem fp (k : ℕ) : 0<fact k := by unfold fact;positivity
theorem up (i : ℕ) : 0 < u i := by unfold u; positivity
theorem uq (i : ℕ) : u i ≤ 1 := by
  unfold u;apply div_le_one_of_le₀ <;> linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem ampRange (k i : ℕ) : 0 ≤ prodP k (u i) ∧ prodP k (u i) ≤ 1 := by
  induction k with
  | zero => simp [prodP]
  | succ k ih =>
    by_cases h : i<k
    · have t := normalizedBlock (k+1) i 1
      rw [block,Nat.choose_eq_zero_of_lt (by omega : i+1<k+1+1)] at t
      simp at t
      rw [←t];norm_num
    have le : ((k:ℝ)+1)*u i≤1 := by
      have l : (k:ℝ) ≤ i := by exact_mod_cast (show k ≤ i by omega)
      have := sUnit i
      push_cast at this
      exact (mul_le_mul_of_nonneg_right (by linarith : (k:ℝ)+1≤(i:ℝ)+1) (up i).le).trans_eq this
    rw [prodP]
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr le), (mul_le_of_le_one_right ih.1
      (sub_le_self _ (mul_nonneg (by positivity) (up i).le))).trans ih.2⟩
theorem dEdge (n : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (edge n i) (n-(1+u i)*t) t := by
  unfold edge
  convert ((hasDerivAt_id' t).const_mul n).sub
    (((hasDerivAt_id' t).pow 2).const_mul (1+u i) |>.div_const 2) using 1
  norm_num;ring


theorem dg (k : ℕ) (n : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (g k n i) (slope k i t*(n-(1+u i)*t)) t := by
  convert (((hasDerivAt_pow (k+1) t).const_mul (((k:ℝ)+2)*n)).sub
      ((hasDerivAt_pow (k+2) t).const_mul (((k:ℝ)+1)*(1+u i)))).const_mul (prodP k (u i)) using 1
  unfold slope K
  simp only [show k+2-1=k+1 by omega,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem dJ (k : ℕ) (n : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (J k n i) (g k n i t*((1+u i)*t-n)) t := by
  have a := (hasDerivAt_pow (k+2) t).const_mul (-n^2)
  have b := (hasDerivAt_pow (k+3) t).const_mul ((2*(k:ℝ)+3)*(1+u i)*n/((k:ℝ)+3))
  have c := (hasDerivAt_pow (k+4) t).const_mul (((k:ℝ)+1)*(1+u i)^2/((k:ℝ)+4))
  convert ((a.add b).sub c).const_mul (prodP k (u i)) using 1
  unfold g
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring
end GP.All
