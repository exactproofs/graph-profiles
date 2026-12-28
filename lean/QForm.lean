import QEnds
import QMom

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


variable (R : Relation)
theorem shuffle {v w : Pop} (p : v.Perm w) (k : ℕ) : num R v k = num R w k := by
  induction k generalizing v w with
  | zero => rfl
  | succ k ih =>
    induction p with
    | nil => rfl
    | cons x q g => rw [num_step,num_step,g];unfold near;rw [ih (q.filter (fun y => R.edge x.1 y.1))]
    | trans _ _ g h => exact g.trans h
    | swap x y v =>
      rw [num_step,num_step,num_step,num_step]
      have e : near R (x::v) y=if R.edge x.1 y.1 then x::near R v y else near R v y := by
        simp only [near,List.filter_cons,R.sym y.1 x.1]
      have f : near R (y::v) x=if R.edge x.1 y.1 then y::near R v x else near R v x := by
        simp only [near,List.filter_cons]
      rw [e,f];split
      · cases k with
        | zero => simp only [num_zero];ring
        | succ k => rw [num_step,num_step,nearComm R v y x];ring
      ring

theorem separate (w : Pop) :
    full R w ∨ ∃ x y t, w.Perm (x::y::t) ∧ R.edge x.1 y.1=false := by
  classical
  induction w with
  | nil => exact .inl trivial
  | cons p w ih =>
    rcases ih with g|⟨x,y,t,h,z⟩
    · by_cases yes : ∀ q∈w, R.edge p.1 q.1=true
      · exact .inl ⟨List.filter_eq_self.mpr yes,g⟩
      right
      by_contra no
      apply yes
      intro q hq
      cases h : R.edge p.1 q.1 with
      | true => rfl
      | false => exact False.elim (no ⟨p,q,_,List.Perm.cons p (List.perm_cons_erase hq),h⟩)
    exact .inr ⟨x,y,p::t,(List.Perm.cons _ h).trans ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _))),z⟩

theorem formula (w : Pop) {i j : Nat} (edge : R.edge i j=false)
    (x y : ℝ) (k : Nat) :
    num R ((i,x)::(j,y)::w) (k+1) = num R w (k+1) +
      y*num R (near R w (j,0)) k + x*num R (near R w (i,0)) k := by
  rw [num_step,num_step]
  simp [near,List.filter_cons,edge]

theorem border4 {w : Pop} {s a b : ℝ} (ok : OK w) (h : 3≤s)
    (p : 0<a) (n : mass w=s*a+b) (e : num R w 2=ref2 s a b) (bd : b=0 ∨ b=a) :
    ref4 s a b ≤ num R w 4 := by
  rcases bd with rfl|rfl
  · rw [add_zero] at n
    simp only [ref2,mul_zero,add_zero] at e
    simpa [ref4] using boundary R ok h p.le n e
  have n' : mass w=(s+1)*b := by linarith
  have e' : num R w 2=choose2 (s+1)*b^2 := by rw [e];unfold ref2 choose2;ring
  have eq : ref4 s b b=choose4 (s+1)*b^4 := by unfold ref4 choose3 choose4;ring
  rw [eq]; exact boundary R ok (by linarith) p.le n' e'

end GP.Q
