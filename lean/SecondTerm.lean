import Volume
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 600000
set_option maxRecDepth 8192


theorem hullError {n : Nat} (hn : 2≤n) :
    dist (volume (12*n^5)) (12*F n 3+n^4) ≤ 100*n^3 := by
  have := powerSmall hn
  have := polynomial hn
  have := coefficient hn
  unfold dist;omega

theorem dyadic {n : Nat} (hn : 1≤n) : ∃ h : Nat, 2^h≤n ∧ n<2^(h+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases zero : n=0
    · exact ⟨0,by omega,by omega⟩
    obtain ⟨h,lo,hi⟩ := ih (by omega)
    by_cases go : n+1 < 2^(h+1)
    · exact ⟨h,by omega,go⟩
    exact ⟨h+1,by omega,by rw [Nat.pow_succ 2 (h+1)];omega⟩

/-- Stronger than (26) at order three. -/
theorem triangleHulls :
    AtMost (fun n => dist (volume (12*n^5)) (12*F n 3+n^4)) (fun n => n^3) :=
  ⟨100,2,fun _ hn => hullError hn⟩

theorem formula3 : Formula26 0 volume := by
  refine ⟨100,2,?_⟩
  intro n hn
  obtain ⟨h,lo,hi⟩ := dyadic (n:=n) (by omega)
  refine ⟨h,lo,hi,?_⟩
  unfold mainTerm scaled
  simp only [show 0+3=3 by rfl,show 0+5=5 by rfl,show 0+1=1 by rfl,show 0+4=4 by rfl, show 2*fac 3=12 by decide]
  rw [Nat.one_mul,Nat.mul_succ]
  have := hullError hn
  omega

theorem allTrianglePairs :
    AtMost (fun n => dist (volume (12*n^5)) (12*M n 3+n^4))
      (fun n => n^3*(root n 3*root n 3)) := by
  have h := triangleCount formula3
  unfold mainTerm scaled smallRate at h
  simp only [show 0+3=3 by rfl,show 0+5=5 by rfl,show 0+1=1 by rfl,show 0+4=4 by rfl, show 2*fac 3=12 by decide,Nat.one_mul] at h
  exact h

end GP.Tri
