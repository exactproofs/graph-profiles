import QGlobal
import QZeta

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


open Filter Topology
theorem tailBound (k : Bool) {n : ℝ} (hn : 0<n) (x : Pt n) :
    n^d k-x.val k ≤ 12*pw k n*(n^2/2-x.e) ∧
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

theorem origin (k : Bool) {n : ℝ} (hn : 0<n) :
    (Pt.left hn 0).e=0 ∧ (Pt.left hn 0).sumA k=0 ∧ (Pt.left hn 0).val k=0 := by
  cases k <;> norm_num [Pt.left,Pt.e,Pt.val,Pt.sumA,firstE,firstA,knot,main,u,amp,g,start]

end GP.Q
