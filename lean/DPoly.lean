import DCurve
import DRoof

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


def fallingB (m n : ℕ) := ((m+2).factorial:ℝ)*(B (n+1) (m+2):ℝ)
def eta (m : ℕ) := ((m:ℝ)+2)*(m-1)/2
def remB (m n : ℕ) := fallingB m n - (n:ℝ)^(m+2) + eta m*(n:ℝ)^(m+1)
def Cbin : ℕ → ℝ
  | 0 => 0
  | m+1 => Cbin m + |eta m*((m:ℝ)+1)|

theorem fallNext (m n : ℕ) : fallingB (m+1) n=fallingB m n * ((n:ℝ)-(m+1)) := by
  have eq : ((m:ℝ)+3)*(B (n+1) (m+3):ℝ)=((n:ℝ)+1)*B n (m+2) := by
    have := congrArg (Nat.cast (R:=ℝ)) (point n (m+2))
    push_cast at this
    exact_mod_cast this
  have f : (B (n+1) (m+2):ℝ)=B n (m+2)+(B n (m+1):ℝ) := by exact_mod_cast pascal n (m+1)
  have e : ((m:ℝ)+2)*(B (n+1) (m+2):ℝ)=((n:ℝ)+1)*B n (m+1) := by
    have z := congrArg (Nat.cast (R:=ℝ)) (point n (m+1))
    push_cast at z
    exact_mod_cast z
  unfold fallingB
  rw [Nat.factorial_succ (m+2),Nat.cast_mul]
  push_cast
  let c : ℝ := ((m+2).factorial:ℝ)
  linear_combination c*eq + c*e - c*((n:ℝ)+1)*f

theorem binBound (m n : ℕ) (h : m≤n) :
    |remB m n| ≤ Cbin m*(n:ℝ)^m := by
  induction m with
  | zero =>
    have t : 2*(B (n+1) 2:ℝ)+((n:ℝ)+1)=((n:ℝ)+1)*((n:ℝ)+1) := by exact_mod_cast tri (n+1)
    norm_num [remB,fallingB,eta,Cbin,Nat.factorial]
    linarith
  | succ m ih =>
    have a : (0:ℝ)≤(n:ℝ)-(m+1) := sub_nonneg.mpr (by exact_mod_cast h)
    have b : (n:ℝ)-(m+1)≤n := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    have eq : remB (m+1) n=remB m n*((n:ℝ)-(m+1))+eta m*((m:ℝ)+1)*(n:ℝ)^(m+1) := by
      unfold remB eta
      rw [fallNext]
      push_cast
      ring
    rw [eq,Cbin,add_mul]
    apply (abs_add _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg (by positivity : 0≤(n:ℝ)^(m+1))]
    have c := ih (by omega)
    rw [pow_succ (n:ℝ) m,←mul_assoc (Cbin m)]
    exact add_le_add (mul_le_mul c b a ((abs_nonneg _).trans c)) le_rfl
end GP.All
