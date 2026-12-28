import Band
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


/-- Missing counts at or above all the explicit reference marks.
   With no mark present the entire row is counted. -/
def Inside (n p E q : Nat) :=
  Missing n (p+3) E q ∧ ∀ z, Marker n (p+1) E z → z ≤ q
noncomputable def interiorRow (n p E : Nat) :=
  sum (fun q => flag (Inside n p E q)) (B n (p+3)+1)
noncomputable def interiorH (n p : Nat) :=
  sum (interiorRow n p) (B n 2+1)

theorem subHoles (n p E : Nat) : interiorRow n p E ≤ holes n (p+3) E := by
  apply sumLe
  intro q _
  by_cases h : Inside n p E q
  · rw [yes h,yes h.1];omega
  · rw [no h];omega

theorem equalHoles {n p E : Nat} (ext : Canonical n (p+3)) :
    interiorRow n p E=holes n (p+3) E := by
  apply sumEq
  intro q
  have eq : Inside n p E q ↔ Missing n (p+3) E q := by
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    intro z m
    obtain ⟨l,u,r,_,a,_⟩ := h.2
    exact Nat.le_trans (compareMarker m ext r) (Nat.le_of_lt a)
  rw [propext eq]

theorem census {n p E z A D L U : Nat} (m : Marker n (p+1) E z)
    (cov : Covers (Row n E (p+3)) A D)
    (low : A≤z+L) (high : ∀ q, Row n E (p+3) q → q ≤ D+U) :
    interiorRow n p E ≤ L+U := by
  have aux (t : Nat) : sum (fun q => flag (Inside n p E q)) t ≤
      min L (t-z) + min U (t-(D+1)) := by
    induction t with
    | zero => simp [sum]
    | succ t ih =>
      rw [sum]
      by_cases x : Inside n p E t
      · rw [yes x]
        obtain ⟨⟨neg,l,u,r,s,lo,up⟩,mark⟩ := x
        have := mark z m
        have := high u s
        have no : ¬(A ≤ t ∧ t ≤ D) := fun h => neg (cov t h.1 h.2)
        omega
      · rw [no x,Nat.add_zero]
        omega
  exact Nat.le_trans (aux _) (Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _))

theorem coarse {n E p : Nat} (hp : p≤1) (big : cutoff34≤n) :
    interiorRow n p E ≤ 2*(enlarge p C34)*n^(p+2) := by
  have hn : 10≤n := Nat.le_trans (by decide : 10≤cutoff34) big
  have cmp : C34 ≤ enlarge p C34 := by unfold enlarge;omega
  by_cases cap : E+20*n≤B n 2
  · obtain ⟨z,m⟩ := markerExists (k:=p+1) hn cap
    obtain ⟨l,h,cov,lo,_,up⟩ := sweep hp big cap m
    have le := census m cov lo up
    have a := (rootSpec n (p+2) (by omega) (by omega)).1
    have r := (rootBounds n (p+2) (by omega) (by omega)).2
    have b := Nat.mul_le_mul_left ((root n (p+2))^(p+1)) a
    rw [Nat.mul_one,← Nat.pow_succ] at b
    have d := Nat.mul_le_mul_left (C34*n^(p+1)) (Nat.le_trans b r)
    rw [show C34*n^(p+1)*(2^(p+2)*n)=C34*2^(p+2)*n^(p+2) by
        rw [Nat.pow_succ n (p+1)];ac_rfl] at d
    have e : C34*2^(p+2) ≤ enlarge p C34 := by unfold enlarge;omega
    have := Nat.mul_le_mul_right (n^(p+2)) cmp
    have := Nat.mul_le_mul_right (n^(p+2)) e
    rw [Nat.mul_assoc];omega
  · have := tri n
    have high : n*n≤2*E+41*n := by omega
    have win := windowBound (outskirts (n:=n) (E:=E) (p:=p) (Or.inr high) (by decide) (by omega))
    have l := subHoles n p E
    have := Nat.mul_le_mul_right (n^(p+2)) (show 41≤enlarge p C34 by
      exact Nat.le_trans (by decide : 41≤C34) cmp)
    rw [Nat.mul_assoc];omega

end GP.Digits.Next
