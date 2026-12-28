import QFit
import QRoof

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def count (k : Bool) (n E : ℕ) := if k then bottom n E else GP.Tri.bottom n E
def fact (k : Bool) : ℝ := if k then 24 else 6

theorem paid {n i E a b r : ℕ} {v : Word} (p : Point n i E a b v r) (j : ℕ) :
    r*elem v (j+1)≤elem (a::b::v) (j+3) := by
  have ab : r≤a*b := by
    by_cases zero : b=0
    · rw [p.zero zero];omega
    have h := Nat.mul_le_mul_left a (show 1≤b by omega)
    rw [Nat.mul_one] at h
    have := p.reserve
    omega
  have e := offset14 v a b (a*b-r) j r 0 (by omega)
  omega

theorem rowEst (k : Bool) {n E : ℕ} (hn : 2≤n) (valid : E≤B n 2)
    (x : Pt (n:ℝ)) (ee : x.e=E) :
    ∃ s : ℝ, 1≤s ∧ s*((n:ℝ)^2-2*E) ≤ 2*(n:ℝ)^2 ∧
    |x.val k-fact k*count k n E| ≤ 220*pw k n*s := by
  obtain ⟨i,a,b,v,r,p,pa⟩ := GP.Tri.findPoint hn valid
  obtain ⟨bd,g3,g4⟩ := pointFit p pa x ee
  have t : 1≤(i:ℝ)+1 := by simp
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  refine ⟨_,t,bd,?_⟩
  cases k
  · have pay : r*elem v 1≤elem (a::b::v) 3 := paid p 0
    obtain ⟨graph,low⟩ := GP.Tri.minSpec hn valid
    have cmp := GP.Tri.pointLower p pa graph
    have up : GP.Tri.bottom n E ≤ elem (a::b::v) 3-r*elem v 1 := low _ (pointRow p 0)
    have a1 : (GP.Tri.bottom n E:ℝ)+r*(elem v 1:ℝ)≤elem (a::b::v) 3 := by
      exact_mod_cast (show GP.Tri.bottom n E+r*elem v 1≤elem (a::b::v) 3 by omega)
    have a2 : (elem (a::b::v) 3:ℝ)≤GP.Tri.bottom n E+r*(elem v 1:ℝ)+2*n := by exact_mod_cast cmp
    norm_num [fact,count,pw]
    have m := mul_le_mul_of_nonneg_left t pos.le
    exact abs_le.mpr ⟨by linarith only [a1,(abs_le.mp g3).1,m,pos],by linarith only [a2,(abs_le.mp g3).2,m,pos]⟩
  have pay : r*elem v 2≤elem (a::b::v) 4 := paid p 1
  obtain ⟨graph,low⟩ := minSpec hn valid
  have cmp := graphLow pos graph x ee
  have up : bottom n E ≤ elem (a::b::v) 4-r*elem v 2 := low _ (pointRow p 1)
  have a1 : (bottom n E:ℝ)+r*(elem v 2:ℝ)≤elem (a::b::v) 4 := by
    exact_mod_cast (show bottom n E+r*elem v 2≤elem (a::b::v) 4 by omega)
  norm_num [fact,count,pw]
  have m : 0≤(n:ℝ)^2*((i:ℝ)+1) := by positivity
  exact abs_le.mpr ⟨by linarith only [a1,(abs_le.mp g4).1,m],by linarith only [cmp,m]⟩

theorem weighted (k : Bool) {n E : ℕ} (hn : 2≤n) (valid : E<B n 2)
    (x : Pt (n:ℝ)) (ee : x.e=E) :
    |x.val k-fact k*count k n E| ≤ 220*(n:ℝ)^d k*(1/((B n 2:ℝ)-E)) := by
  obtain ⟨s,sp,bd,h⟩ := rowEst k hn valid.le x ee
  have t : (2:ℝ)*B n 2+n=(n:ℝ)*n := by exact_mod_cast tri n
  have m : (0:ℝ)<(B n 2:ℝ)-E := sub_pos.mpr (by exact_mod_cast valid)
  have l : s≤(n:ℝ)^2*(1/((B n 2:ℝ)-E)) := by
    rw [←mul_div_assoc,mul_one]
    apply (le_div_iff₀ m).mpr
    linarith only [bd,congrArg (fun z => s*z) t,show 0≤s*(n:ℝ) from mul_nonneg (by linarith) (by positivity)]
  have p : 0≤pw k n := by cases k <;> simp [pw]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left l (show 0≤220*pw k n by positivity)).trans
  cases k <;> norm_num [pw,d] <;> apply le_of_eq <;> ring

end GP.Q
