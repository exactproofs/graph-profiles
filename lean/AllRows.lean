import FiniteGaps

namespace GP.Gaps
open Rows
set_option autoImplicit false

/-- Block prefix ending before a=b. The capacity requirement is only b+1 ≤ n. -/
theorem prefix_bound {n k b : Nat} (pk : 2 ≤ k) (h : b+1 ≤ n) :
    sum (blockSum k) b ≤ sum (holes n (k+1)) (B b 2) := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [sum,pas2,sumSpan]
    apply Nat.add_le_add (ih (by omega))
    apply sumLe
    intro i hi
    unfold contribution
    split
    · next kr => exact rowLower pk kr hi h
    · omega

/-- The finite inequality in (25), including n=0 and empty index ranges.
    No reflection of rows and no lower bound on the number of vertices. -/
theorem finiteAll (n k : Nat) (pk : 2 ≤ k) :
    sum (blockSum k) (n-1) ≤ H n (k+1) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ b =>
    apply Nat.le_trans (prefix_bound (b:=b) pk (Nat.le_refl (b+1)))
    apply sumMono
    exact Nat.le_trans (mono (Nat.le_succ b) 2) (Nat.le_succ _)

end GP.Gaps
#print axioms GP.Gaps.prefix_bound
#print axioms GP.Gaps.finiteAll
#check GP.Gaps.finiteAll
