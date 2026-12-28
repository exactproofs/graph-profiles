import QRow
import QTail
import QHarm

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def error (k : Bool) (n t : ℕ) :=
  220*(n:ℝ)^d k*(harmonic (B n 2)-harmonic (B n 2-t))
def rows (k : Bool) (n t : ℕ) := fact k*(sum (count k n) t:ℝ)
theorem nextError (k : Bool) {n t : ℕ} (ht : t<B n 2) :
    error k n (t+1)=error k n t + 220*(n:ℝ)^d k*(1/((B n 2:ℝ)-t)) := by
  have h : B n 2-t=B n 2-(t+1)+1 := by omega
  have g : ((B n 2-(t+1):ℕ):ℝ)+1=(B n 2:ℝ)-t := by
    rw [Nat.cast_sub (by omega : t+1≤B n 2),Nat.cast_add,Nat.cast_one];ring
  unfold error
  rw [h,harmonic,g];ring
theorem grid (k : Bool) {n : ℕ} (hn : 2≤n) (t : ℕ) (ht : t≤B n 2) (y : Pt (n:ℝ)) (ey : y.e=t) :
    rows k n t-error k n t ≤ y.sumA k ∧ y.sumA k ≤ rows k n t+error k n t+y.val k := by
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  induction t generalizing y with
  | zero =>
    have a := origin k pos
    have h := Pt.compare k (Pt.left pos 0) y pos (by simp [a.1,ey])
    have m := h.mono
    have l := h.lo
    have r := h.hi
    simp [a.1,a.2.1,a.2.2,ey] at m l r
    simp [rows,error,sum];constructor <;> linarith
  | succ t ih =>
    obtain ⟨x,xe⟩ := gridExists hn (show t≤B n 2 by omega)
    obtain ⟨p,q⟩ := ih (by omega) x xe
    have w := abs_le.mp (weighted k hn ht x xe)
    rw [Nat.cast_succ] at ey
    have h := Pt.compare k x y pos (by rw [xe,ey];linarith)
    have l := h.lo
    have r := h.hi
    rw [xe,ey] at l r
    have eq : rows k n (t+1)=rows k n t+fact k*count k n t := by
      unfold rows;rw [sum,Nat.cast_add,mul_add]
    rw [nextError k ht,eq]
    exact ⟨by linarith only [p,w.1,l],by linarith only [q,w.2,r]⟩

theorem integralError (k : Bool) {n h : ℕ} (hn : 2≤n) (hi : n<2^(h+1)) :
    |rows k n (B n 2)+(n:ℝ)^(d k+1)/2-integral k*(n:ℝ)^(d k+2)| ≤
      670*(n:ℝ)^d k*((h:ℝ)+1) := by
  obtain ⟨x,xe⟩ := gridExists hn (le_refl _)
  have p := grid k hn (B n 2) (le_refl _) x xe
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have t : (2:ℝ)*B n 2+n=(n:ℝ)*n := by exact_mod_cast tri n
  have e : (n:ℝ)^2/2-x.e=(n:ℝ)/2 := by rw [xe];linarith
  obtain ⟨v,l,r⟩ := tailBound k pos x
  rw [e] at v l r
  have u1 : x.val k≤(n:ℝ)^d k := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<n/2 by positivity)
    exact l.trans r
  have u2 := mul_le_mul_of_nonneg_right v (show (0:ℝ)≤n/2 by positivity)
  have eq : pw k n * (n:ℝ)^2=(n:ℝ)^d k := by cases k <;> simp [pw,d] <;> ring
  have err : error k n (B n 2)≤660*(n:ℝ)^d k*((h:ℝ)+1) := by
    simp only [error,Nat.sub_self,harmonic,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left (harBound hi) (show (0:ℝ)≤(n:ℝ)^d k by positivity)]
  have np : 0≤(n:ℝ)^d k := by positivity
  have hp := mul_nonneg np (Nat.cast_nonneg (α:=ℝ) h)
  rw [pow_succ (n:ℝ) (d k)]
  exact abs_le.mpr ⟨by linarith only [p.2,r,u1,err,np,hp],by linarith only [p.1,l,u2,eq,err,np,hp]⟩

end GP.Q
