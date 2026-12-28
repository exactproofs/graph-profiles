import DFit
import QHarm

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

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


theorem rowEst (j : ℕ) {n E : ℕ} (hn : 2≤n) (valid : E≤B n 2)
    (x : Pt (n:ℝ)) (ee : x.e=E) :
    ∃ s : ℝ, 1≤s ∧ s*((n:ℝ)^2-2*E) ≤ 2*(n:ℝ)^2 ∧
    |x.val (j+1)-fact (j+1)*bottom j n E| ≤ errC (j+1)*(n:ℝ)^(j+1)*s := by
  obtain ⟨i,a,b,v,r,p,pa⟩ := GP.Tri.findPoint hn valid
  obtain ⟨bd,g⟩ := pointFit j p pa x ee
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  refine ⟨_,by simp,bd,?_⟩
  have pay := paid p j
  obtain ⟨graph,low⟩ := minSpec j hn valid
  have cmp := graphLow (k:=j+1) (by omega) pos graph x ee
  have m := low _ (pointRow p j)
  have a1 : (bottom j n E:ℝ)+r*(elem v (j+1):ℝ)≤elem (a::b::v) (j+3) := by
    exact_mod_cast (show bottom j n E+r*elem v (j+1)≤elem (a::b::v) (j+3) by omega)
  rw [abs_of_nonpos (sub_nonpos.mpr cmp)]
  linarith only [mul_le_mul_of_nonneg_left a1 (fp (j+1)).le,g]

theorem weighted (j : ℕ) {n E : ℕ} (hn : 2≤n) (valid : E<B n 2)
    (x : Pt (n:ℝ)) (ee : x.e=E) :
    |x.val (j+1)-fact (j+1)*bottom j n E| ≤ errC (j+1)*(n:ℝ)^d (j+1)*(1/((B n 2:ℝ)-E)) := by
  obtain ⟨s,sp,bd,h⟩ := rowEst j hn valid.le x ee
  have t : (2:ℝ)*B n 2+n=(n:ℝ)*n := by exact_mod_cast tri n
  have m : (0:ℝ)<(B n 2:ℝ)-E := sub_pos.mpr (by exact_mod_cast valid)
  have l : s≤(n:ℝ)^2*(1/((B n 2:ℝ)-E)) := by
    rw [←mul_div_assoc,mul_one]
    apply (le_div_iff₀ m).mpr
    linarith only [bd,congrArg (fun z => s*z) t,show 0≤s*(n:ℝ) from mul_nonneg (by linarith) (by positivity)]
  have p : 0≤(n:ℝ)^(j+1) := by positivity
  apply h.trans
  apply (mul_le_mul_of_nonneg_left l (show 0≤errC (j+1)*(n:ℝ)^(j+1) by positivity)).trans
  apply le_of_eq;unfold d;ring
def error (j : ℕ) (n t : ℕ) :=
  errC (j+1)*(n:ℝ)^d (j+1)*(GP.Q.harmonic (B n 2)-GP.Q.harmonic (B n 2-t))
def rows (j : ℕ) (n t : ℕ) := fact (j+1)*(sum (bottom j n) t:ℝ)
theorem nextError (j : ℕ) {n t : ℕ} (ht : t<B n 2) :
    error j n (t+1)=error j n t + errC (j+1)*(n:ℝ)^d (j+1)*(1/((B n 2:ℝ)-t)) := by
  have h : B n 2-t=B n 2-(t+1)+1 := by omega
  have g : ((B n 2-(t+1):ℕ):ℝ)+1=(B n 2:ℝ)-t := by
    rw [Nat.cast_sub (by omega : t+1≤B n 2),Nat.cast_add,Nat.cast_one];ring
  unfold error
  rw [h,GP.Q.harmonic,g];ring
theorem grid (j : ℕ) {n : ℕ} (hn : 2≤n) (t : ℕ) (ht : t≤B n 2) (y : Pt (n:ℝ)) (ey : y.e=t) :
    rows j n t-error j n t ≤ y.sumA (j+1) ∧ y.sumA (j+1) ≤ rows j n t+error j n t+y.val (j+1) := by
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  induction t generalizing y with
  | zero =>
    have a := origin (k:=j+1) (by omega) pos
    have h := Pt.compare (j+1) (Pt.left pos 0) y pos (by simp [a.1,ey])
    have m := h.mono
    have l := h.lo
    have r := h.hi
    simp [a.1,a.2.1,a.2.2,ey] at m l r
    simp [rows,error,sum];constructor <;> linarith
  | succ t ih =>
    obtain ⟨x,xe⟩ := gridExists hn (show t≤B n 2 by omega)
    obtain ⟨p,q⟩ := ih (by omega) x xe
    have w := abs_le.mp (weighted j hn ht x xe)
    rw [Nat.cast_succ] at ey
    have h := Pt.compare (j+1) x y pos (by rw [xe,ey];linarith)
    have l := h.lo
    have r := h.hi
    rw [xe,ey] at l r
    have eq : rows j n (t+1)=rows j n t+fact (j+1)*bottom j n t := by
      unfold rows;rw [sum,Nat.cast_add,mul_add]
    rw [nextError j ht,eq]
    exact ⟨by linarith only [p,w.1,l],by linarith only [q,w.2,r]⟩


def L (k : ℕ) : ℝ := 3*errC k+K k+1
theorem integralError (j : ℕ) {n h : ℕ} (hn : 2≤n) (hi : n<2^(h+1)) :
    |rows j n (B n 2)+(n:ℝ)^(d (j+1)+1)/2-integral (j+1)*(n:ℝ)^(d (j+1)+2)| ≤
      L (j+1)*(n:ℝ)^d (j+1)*((h:ℝ)+1) := by
  obtain ⟨x,xe⟩ := gridExists hn (le_refl _)
  have p := grid j hn (B n 2) (le_refl _) x xe
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have t : (2:ℝ)*B n 2+n=(n:ℝ)*n := by exact_mod_cast tri n
  have e : (n:ℝ)^2/2-x.e=(n:ℝ)/2 := by rw [xe];linarith
  obtain ⟨v,l,r⟩ := tailBound (j+1) pos x
  rw [e] at v l r
  have u1 : x.val (j+1)≤(n:ℝ)^d (j+1) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<n/2 by positivity)
    exact l.trans r
  have u2 := mul_le_mul_of_nonneg_right v (show (0:ℝ)≤n/2 by positivity)
  have eq : pw (j+1) n * (n:ℝ)^2=(n:ℝ)^d (j+1) := by unfold pw d;ring
  have err : error j n (B n 2)≤3*errC (j+1)*(n:ℝ)^d (j+1)*((h:ℝ)+1) := by
    simp only [error,Nat.sub_self,GP.Q.harmonic,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left (GP.Q.harBound hi) (show (0:ℝ)≤errC (j+1)*(n:ℝ)^d (j+1) by positivity)]
  have np : 0≤(n:ℝ)^d (j+1) := by positivity
  have hp := mul_nonneg np (Nat.cast_nonneg (α:=ℝ) h)
  rw [pow_succ (n:ℝ) (d (j+1))]
  have kp := Kp (j+1)
  have f := mul_nonneg kp.le np
  have g := mul_nonneg kp.le hp
  have eq2 := congrArg (fun z => K (j+1)*z) eq
  dsimp only at eq2
  rw [show K (j+1)*pw (j+1) n*((n:ℝ)/2)*((n:ℝ)/2)=K (j+1)*(n:ℝ)^d (j+1)/4 by rw [←eq];ring] at u2
  unfold L
  exact abs_le.mpr ⟨by linarith only [p.2,r,u1,err,np,hp,f,g],by linarith only [p.1,l,u2,err,np,hp,f,g]⟩

end GP.All
