import DSec

noncomputable section
namespace GP.All
open GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

structure Pt (n : ℝ) where
  i : ℕ
  t : ℝ
  l : stop n i ≤ t
  h : t ≤ n
namespace Pt
variable {n : ℝ} (k : ℕ) (x y z : Pt n)
def e := edge n x.i x.t
def val := g k n x.i x.t
def sumA := area k n x.i x.t
structure Chain : Prop where
  order : x.e ≤ y.e
  mono : x.val k ≤ y.val k
  lip : y.val k-x.val k ≤ K k*pw k n*(y.e-x.e)
  lo : x.val k*(y.e-x.e) ≤ y.sumA k-x.sumA k
  hi : y.sumA k-x.sumA k ≤ y.val k*(y.e-x.e)

theorem Chain.trans (p : Chain k x y) (q : Chain k y z) : Chain k x z := by
  refine ⟨p.order.trans q.order,p.mono.trans q.mono,?_,?_,?_⟩
  · linarith only [p.lip,q.lip]
  · linarith only [p.lo,q.lo,mul_le_mul_of_nonneg_right p.mono (sub_nonneg.mpr q.order)]
  linarith only [p.hi,q.hi,mul_le_mul_of_nonneg_right q.mono (sub_nonneg.mpr p.order)]
theorem within (hn : 0<n) (idx : x.i=y.i) (h : y.t≤x.t) : Chain k x y := by
  have l := x.l
  rw [idx] at l
  have E : edge n y.i x.t ≤ edge n y.i y.t := by
    rcases h.eq_or_lt with he|lt
    · rw [he]
    exact (rev y.l lt).le
  have v := revG k hn y.l h
  have t := (sBounds (i:=y.i) k ((side hn y.i).1.le.trans l) x.h).2
  have j := stepJ k hn y.l h
  constructor <;> simp only [e,val,sumA,area,idx]
  · exact E
  · exact v
  · exact (stepG k hn y.l h).2.trans
      (mul_le_mul_of_nonneg_right (t.1.trans t.2) (sub_nonneg.mpr E))
  · linarith only [j.1]
  linarith only [j.2]
def left (hn : 0<n) (i : ℕ) : Pt n := ⟨i,n,(side hn i).2.le,le_rfl⟩
def right (hn : 0<n) (i : ℕ) : Pt n := ⟨i,stop n i,le_rfl,(side hn i).2.le⟩
theorem join (hn : 0<n) (i : ℕ) : Chain k (right hn i) (left hn (i+1)) := by
  constructor <;> simp [right,left,e,val,sumA,lastE,lastG,lastA,firstE]
theorem before (hn : 0<n) (h : x.i<y.i) : Chain k x y := by
  have reach (i : ℕ) (hl : x.i < i) : Chain k x (left hn i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases eq : x.i=i
      · exact Chain.trans k x (right hn i) _ (within k x _ hn eq (by simp [right,←eq,x.l])) (join k hn i)
      exact Chain.trans k x (left hn i) _ (ih (by omega))
        (Chain.trans k _ (right hn i) _ (within k _ _ hn rfl (side hn i).2.le) (join k hn i))
  exact Chain.trans k x _ y (reach _ h) (within k _ _ hn rfl y.h)
theorem compare (hn : 0<n) (h : x.e≤y.e) : Chain k x y := by
  rcases lt_trichotomy x.i y.i with l|eq|r
  · exact before k x y hn l
  · apply within k x y hn eq
    unfold e at h;rw [eq] at h
    have a := x.l; rw [eq] at a
    exact le_of_not_gt fun t => (not_le.mpr (rev a t)) h
  have c := before k y x hn r
  have E := le_antisymm h c.order
  have H := c.hi
  have L := c.lo
  have T := c.lip
  rw [E,sub_self,mul_zero] at H L T
  have eqv : x.val k=y.val k := by linarith only [c.mono,T]
  have eqa : x.sumA k=y.sumA k := by linarith only [H,L]
  constructor <;> simp [E,eqv,eqa]

end Pt

open Filter Topology
def integral (k : ℕ) := 1/den k*(3-((k:ℝ)+1)*k*expandZ Z k 2)
theorem areaLimit (k : ℕ) (n : ℝ) :
    Tendsto (knot k n) atTop (𝓝 (integral k * n^(d k+2))) := by
  have eq : integral k=2/den k*(3-((k:ℝ)+1)*k*expandZ Z k 2)/2 := by unfold integral;ring
  rw [eq]
  exact ((piecesLimit k).div_const 2).mul_const _
theorem gLimit (k : ℕ) (n : ℝ) :
    Tendsto (fun i => g k n i n) atTop (𝓝 (n^d k)) := by
  have u0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h (m : ℕ) : Tendsto (fun j => prodP m (u j)) atTop (𝓝 1) := by
    induction m with
    | zero => exact tendsto_const_nhds
    | succ m ih =>
      simpa [prodP] using ih.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub (u0.const_mul ((m:ℝ)+1)))
  let f := fun x : ℝ => ((k:ℝ)+2)*n*n^(k+1)-((k:ℝ)+1)*(1+x)*n^(k+2)
  have hc : Continuous f := by unfold f;fun_prop
  have e : 1*f 0=n^d k := by unfold f d;ring
  exact e ▸ (h k).mul ((hc.tendsto 0).comp u0)
theorem eLimit (n : ℝ) : Tendsto (start n) atTop (𝓝 (n^2/2)) := by
  have u0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [start] using (((tendsto_const_nhds (x:=(1:ℝ))).sub u0).mul_const (n^2)).div_const 2
theorem tailBound (k : ℕ) {n : ℝ} (hn : 0<n) (x : Pt n) :
    n^d k-x.val k ≤ K k*pw k n*(n^2/2-x.e) ∧
    x.val k*(n^2/2-x.e) ≤ integral k*n^(d k+2)-x.sumA k ∧
    integral k*n^(d k+2)-x.sumA k ≤ n^d k*(n^2/2-x.e) := by
  have h : ∀ᶠ i in atTop, Pt.Chain k x (Pt.left hn i) :=
    (eventually_gt_atTop x.i).mono fun _ hi => Pt.before k _ _ hn hi
  have a := (areaLimit k n).sub_const (x.sumA k)
  have e := (eLimit n).sub_const x.e
  have g' := gLimit k n
  refine ⟨le_of_tendsto_of_tendsto ((gLimit k n).sub_const (x.val k)) (e.const_mul _) ?_,
    le_of_tendsto_of_tendsto (e.const_mul _) a ?_,
    le_of_tendsto_of_tendsto a (g'.mul e) ?_⟩
  · exact h.mono fun i c => by simpa only [Pt.left,Pt.e,Pt.val,firstE] using c.lip
  · exact h.mono fun i c => by simpa only [Pt.left,Pt.e,Pt.sumA,firstE,firstA] using c.lo
  exact h.mono fun i c => by simpa only [Pt.left,Pt.e,Pt.val,Pt.sumA,firstE,firstA] using c.hi


theorem origin {k : ℕ} (hk : 1≤k) {n : ℝ} (hn : 0<n) :
    (Pt.left hn 0).e=0 ∧ (Pt.left hn 0).sumA k=0 ∧ (Pt.left hn 0).val k=0 := by
  have t := normalizedBlock k 0 1
  rw [block,Nat.choose_eq_zero_of_lt (by omega : 0+1<k+1)] at t
  simp at t
  simp [Pt.left,Pt.e,Pt.val,Pt.sumA,firstE,firstA,knot,g,start,←t]
  norm_num [u]
end GP.All
