import Short
import Counting
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


/-- For both target orders the entire template path follows from
the one lower comparison with a canonical graph on the same n. -/
theorem toCores {n E p : Nat} (hp : p≤1) (big : cutoff34≤n)
    (hi : E+20*n ≤ B n 2) (ext : Canonical n (p+3)) :
    RowCores n p E C34 := by
  obtain ⟨W,m⟩ := measure n (p+1) big (by omega)
  by_cases cost : 21*(side W*side W) ≤ E
  · obtain ⟨D,h⟩ := Layout.concreteExists m
    exact Layout.regular h cost hi ext
  exact shortPath m (by omega)

/-- The only comparison left for the hole bound. -/
def Extremal (d : Nat) := ∃ N, ∀ n : Nat, N ≤ n → Canonical n d

theorem deriveInputs {p : Nat} (hp : p≤1) (ext : Extremal (p+3)) :
    RowInputs p := by
  obtain ⟨N,g⟩ := ext
  refine ⟨C34,max N cutoff34,by decide,?_⟩
  intro n hn E _ _ high
  have t := tri n
  have h := g n (by omega)
  have he : E+20*n ≤ B n 2 := by unfold C34 at high;omega
  exact ⟨toCores hp (by omega) he h,fun _ _ big l r => toRound h (by decide) big l r⟩

theorem holes34 {p : Nat} (hp : p≤1) (ext : Extremal (p+3)) :
    AtMost (fun n => H n (p+3)) (smallRate p) :=
  lowOrders hp (missingFromRows (deriveInputs hp ext))

theorem triangles (ext : Extremal 3) :
    AtMost (fun n => H n 3) (fun n => n^3*(root n 3*root n 3)) := holes34 (p:=0) (by decide) ext

theorem fours (ext : Extremal 4) :
    AtMost (fun n => H n 4) (fun n => n^4*(root n 3*root n 3)) := holes34 (p:=1) (by decide) ext

theorem counts34 {p : Nat} {v : Nat → Nat} (hp : p≤1) (ext : Extremal (p+3))
    (sum : Formula26 p v) :
    AtMost (fun n => dist (mainTerm p v n) (scaled p (M n (p+3)) n)) (smallRate p) :=
  (A34 hp (deriveInputs hp ext) sum).2

end GP.Digits.Next
