import DGlobal
import Short

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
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

def liftB (R : GP.Relation) : GP.Affine.Relation := ⟨R.edge,R.sym,R.irr⟩
def units (w : Word) : Pop := w.map fun j => (j,1)
theorem nearUnits (R : GP.Relation) (x : ℕ) (w : Word) :
    near (liftB R) (units w) (x,1)=units (w.filter (R.edge x)) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    unfold near units liftB at *
    cases h : R.edge x y <;> simp [liftB,h,ih]
theorem unitCount (R : GP.Relation) (k : ℕ) (w : Word) :
    num (liftB R) (units w) k=(c R w k:ℝ) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    induction w with
    | nil => simp [units]
    | cons x w h =>
      change num (liftB R) ((x,1)::units w) (k+1)=_
      rw [num_step,nearUnits,h,ih,GP.Rows.cons]
      simp

theorem gRef (k i : ℕ) (n t : ℝ) :
    g k n i t=fact k*target (i+1) (t*u i) (n-t) (k+1) := by
  unfold fact target
  rw [mul_comm t,mul_add,normalizedBlock (k+1),←mul_assoc,Nat.factorial_succ (k+1),
     Nat.cast_mul,mul_assoc (((k+1+1:ℕ):ℝ)) _ _,normalizedBlock,prodP]
  unfold g
  push_cast
  ring
theorem graphLow {n E q k : ℕ} (hk : 1≤k) (hn : 0<(n:ℝ)) (h : Row n E (k+2) q)
    (x : Pt (n:ℝ)) (e : x.e=E) : x.val k ≤ fact k*q := by
  obtain ⟨G,sz,e1,q1⟩ := h
  have ok : OK (units G.w) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact zero_le_one
  have p := lt_of_lt_of_le (side hn x.i).1 x.l
  have v := up x.i
  rw [Pt.val,gRef,←q1,←unitCount]
  apply mul_le_mul_of_nonneg_left _ (fp k).le
  apply density (liftB G.rel) ok (by omega : 2≤k+1) (by positivity)
    (sub_nonneg.mpr x.h) (by linarith [turn x.l])
  · rw [←num_one (liftB G.rel),unitCount,c1,show G.w.length=n from sz]
    push_cast;unfold u;field_simp
  · rw [unitCount,e1,Nat.cast_succ];exact e.symm.trans (edgeRef _ _ _)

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


end GP.All
