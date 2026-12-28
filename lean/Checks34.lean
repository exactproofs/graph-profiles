import NoFactor
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem lowerZone {n p E : Nat} (under : (p+2)*(2*E) ≤ (p+1)*(n*n)) :
    interiorRow n p E=holes n (p+3) E := by
  apply sumEq
  intro q
  have eq : Inside n p E q ↔ Missing n (p+3) E q := by
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    intro z m
    cases m with
    | zero _ => omega
    | positive above _ _ _ _ _ _ _ => exact False.elim (Nat.not_lt_of_le under above)
  rw [propext eq]

noncomputable def lowerH (n p : Nat) :=
  sum (fun E => if (p+2)*(2*E) ≤ (p+1)*(n*n) then holes n (p+3) E else 0) (B n 2+1)

theorem lowUnconditional {p : Nat} (hp : p ≤ 1) : AtMost (fun n => lowerH n p) (smallRate p) := by
  obtain ⟨C,N,h⟩ := inside34 hp
  refine ⟨C,N,fun n hn => Nat.le_trans ?_ (h n hn)⟩
  apply sumLe
  intro E _
  split
  · next le => exact Nat.le_of_eq (lowerZone le).symm
  · exact Nat.zero_le _

theorem triangleLower : AtMost (fun n => lowerH n 0) (fun n => n^3*(root n 3*root n 3)) :=
  lowUnconditional (by decide)

theorem fourLower : AtMost (fun n => lowerH n 1) (fun n => n^4*(root n 3*root n 3)) :=
  lowUnconditional (by decide)

theorem triangleHole : 1 ≤ interiorRow 12 0 31 := by
  rw [lowerZone (by decide)]
  exact rowHoles (a:=8) (r:=3) (k:=2) (by decide) (by decide) (by decide) (by decide)

theorem fourHoles : 2 ≤ interiorRow 13 1 49 := by
  rw [lowerZone (by decide)]
  exact rowHoles (a:=10) (r:=4) (k:=3) (by decide) (by decide) (by decide) (by decide)

theorem pointThree : Point 10 1 31 4 2 [4] 1 := by
  exact ⟨⟨rfl,rfl,by decide,by simp⟩,rfl,by decide,by decide⟩

theorem pointFour : Point 14 2 71 4 2 [4,4] 1 := by
  exact ⟨⟨rfl,rfl,by decide,by simp⟩,rfl,by decide,by decide⟩

theorem denseThree : Row 10 31 3 28 := pointRow pointThree 0
theorem denseFour : Row 14 71 4 112 := pointRow pointFour 1

end GP.Digits.Next
