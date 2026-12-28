import QGlobal
import QLift

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


theorem samples {n : ℝ} (hn : 0<n) (i : ℕ) {e : ℝ} (lo : 0≤e) (hi : e≤start n i) :
    ∃ x : Pt n, x.e=e := by
  induction i with
  | zero =>
    exact ⟨Pt.left hn 0,by change edge n 0 n=e;rw [firstE];norm_num [start,u] at hi ⊢;linarith⟩
  | succ i ih =>
    by_cases small : e≤start n i
    · exact ih small
    rw [←lastE] at hi
    have hc : ContinuousOn (edge n i) (Set.Icc (stop n i) n) :=
      fun t _ => (dEdge n i t).continuousAt.continuousWithinAt
    obtain ⟨t,⟨a,b⟩,eq⟩ := intermediate_value_Icc' (side hn i).2.le hc
      (show e ∈ Set.Icc (edge n i n) (edge n i (stop n i)) from ⟨by rw [firstE];linarith,hi⟩)
    exact ⟨⟨i,t,a,b⟩,eq⟩

theorem gridExists {n E : ℕ} (hn : 2≤n) (valid : E≤B n 2) :
    ∃ x : Pt (n:ℝ), x.e=E := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have e : (2:ℝ)*B n 2+n=(n:ℝ)*n := by exact_mod_cast tri n
  apply samples hp (n-1) (by positivity)
  have h : ((n-1:ℕ):ℝ)+1=n := by exact_mod_cast (show n-1+1=n by omega)
  rw [start,u,h]
  have z : (1/(n:ℝ))*n^2=n := by field_simp;ring
  linarith [show (E:ℝ)≤B n 2 by exact_mod_cast valid]

theorem edgeRef (i : ℕ) (n t : ℝ) :
    edge n i t=ref2 ((i:ℝ)+1) (t*u i) (n-t) := by
  unfold edge ref2 choose2 u
  field_simp;ring
theorem gRef (i : ℕ) (n t : ℝ) :
    g true n i t=24*ref4 ((i:ℝ)+1) (t*u i) (n-t) ∧
    g false n i t=6*ref3 ((i:ℝ)+1) (t*u i) (n-t) := by
  norm_num [g,amp,ref4,ref3,choose2,choose3,choose4,u]
  constructor <;> field_simp <;> ring
theorem graphLow {n E q : ℕ} (hn : 0<(n:ℝ)) (h : Row n E 4 q)
    (x : Pt (n:ℝ)) (e : x.e=E) : x.val true ≤ 24*q := by
  have p := lt_of_lt_of_le (side hn x.i).1 x.l
  have v := up x.i
  rw [Pt.val,(gRef _ _ _).1]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have z := finite4 h (s:=x.i+1) (a:=x.t*u x.i) (b:=n-x.t) (by omega)
    (by positivity) (sub_nonneg.mpr x.h) (by linarith [turn x.l])
  push_cast at z
  apply z
  · unfold u;field_simp
  · exact e.symm.trans (edgeRef _ _ _)

end GP.Q
