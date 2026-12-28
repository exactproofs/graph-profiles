import QSpot

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


variable {n b r : ℝ} {i : ℕ}
theorem smallMove (_hn : 0<n) (lb : 0≤b) (hr : 0≤r) (rs : b+r≤(n-b)*u i)
    (zr : b=0 ∨ 1≤b) (rz : b=0 → r=0) :
    ∃ y z : Pt n, y.i=i ∧ y.t=n-b ∧ z.i=i ∧ y.t≤z.t ∧ z.t≤y.t+1 ∧ z.e=y.e-r := by
  have p := up i
  have l : stop n i ≤ n-b := by
    unfold stop
    apply (div_le_iff₀ (by linarith : 0<1+u i)).mpr
    linarith
  let y : Pt n := ⟨i,n-b,l,by linarith⟩
  rcases zr with t|t
  · exact ⟨y,y,rfl,rfl,rfl,le_rfl,by linarith,by rw [rz t,sub_zero]⟩
  have hc : ContinuousOn (edge n i) (Set.Icc (n-b) (n-b+1)) :=
    fun t _ => (dEdge n i t).continuousAt.continuousWithinAt
  have low : edge n i (n-b+1) ≤ edge n i (n-b)-r := by unfold edge;linarith
  obtain ⟨q,⟨a,c⟩,eq⟩ := intermediate_value_Icc' (by linarith : n-b≤n-b+1) hc
    (show edge n i (n-b)-r ∈ Set.Icc (edge n i (n-b+1)) (edge n i (n-b)) from ⟨low,by linarith⟩)
  exact ⟨y,⟨i,q,l.trans a,by linarith⟩,rfl,rfl,rfl,a,c,eq⟩

theorem slopeDiff (k : Bool) {a t : ℝ} (l : 0≤a) (h : a≤t) (r : t≤a+1) (p : t≤n) :
    slope k i t-slope k i a ≤ if k then 24*n else 6 := by
  obtain ⟨lo,hi⟩ := ampRange k i
  unfold slope
  split
  · have u1 : t^2-a^2 ≤ 2*n := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left u1 lo, mul_le_mul_of_nonneg_right hi (l.trans (h.trans p))]
  nlinarith
theorem moveCost (k : Bool) (hn : 1≤n) (y z : Pt n) (eq : z.i=y.i)
    (le : y.t≤z.t) (one : z.t≤y.t+1) (hr : 0≤r) (rn : r≤n) (ed : z.e=y.e-r) :
    |z.val k-y.val k+slope k y.i y.t*r| ≤ 24*pw k n := by
  have h := z.h
  have p := (side (by linarith : 0<n) y.i).1.le.trans y.l
  have bound := stepG k (by linarith : 0<n) y.l le
  unfold Pt.val
  unfold Pt.e at ed
  rw [eq] at ed ⊢
  rw [ed] at bound
  have m := mul_le_mul_of_nonneg_right (slopeDiff (i:=y.i) k p le one h) hr
  have q : (if k then 24*n else 6)*r≤24*pw k n := by
    cases k <;> simp [pw] <;> nlinarith
  have v : 0≤pw k n := by cases k <;> simp [pw] <;> nlinarith
  exact abs_le.mpr ⟨by linarith only [m,q,bound.2],by linarith only [v,bound.1]⟩
end GP.Q
