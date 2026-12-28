import QLine
import SecondTerm

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def units (w : Word) : Pop := w.map fun j => (j,1)
theorem nearUnits (R : Relation) (x : ℕ) (w : Word) :
    near R (units w) (x,1)=units (w.filter (R.edge x)) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    unfold near units at *
    cases h : R.edge x y <;> simp [h,ih]
theorem unitCount (R : Relation) (k : ℕ) (w : Word) :
    num R (units w) k=(c R w k:ℝ) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    induction w with
    | nil => simp [units]
    | cons x w h =>
      change num R ((x,1)::units w) (k+1)=_
      rw [num_step,nearUnits,h,ih,GP.Rows.cons]
      simp
theorem finite4 {n e q : ℕ} (h : Row n e 4 q)
    {s : ℕ} {a b : ℝ} (hs : 1≤s) (p : 0<a) (l : 0≤b) (r : b≤a)
    (N : (n:ℝ)=s*a+b) (E : (e:ℝ)=ref2 s a b) : ref4 s a b ≤ q := by
  by_cases big : 3≤s
  · obtain ⟨G,sz,e1,q1⟩ := h
    have ok : OK (units G.w) := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact zero_le_one
    rw [←q1,←unitCount]
    apply line4 G.rel big p ok b l r
    · rw [←num_one G.rel,unitCount,c1,show G.w.length=n from sz,N]
    · rw [unitCount,e1,E]
  rcases (show s=1 ∨ s=2 by omega) with rfl|rfl <;> norm_num [ref4,choose4,choose3]

end GP.Q
