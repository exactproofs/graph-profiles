import Thin
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem totalInterior {n p L U X V : Nat} (bad : Nat → Prop)
    (count : sum (fun E => flag (bad E)) (B n 2+1) ≤ X)
    (rare : ∀ E, E ≤ B n 2 → bad E → interiorRow n p E ≤ V)
    (usual : ∀ E, E ≤ B n 2 → ¬bad E → interiorRow n p E ≤ L+U) :
    interiorH n p ≤ (B n 2+1)*(L+U)+X*V := by
  have aux (m : Nat) (hm : m ≤ B n 2+1) :
      sum (interiorRow n p) m ≤ m*(L+U)+sum (fun E => flag (bad E)) m * V := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      have rec := ih (by omega)
      rw [sum,Nat.succ_mul, sum, Nat.add_mul]
      by_cases g : bad m
      · rw [yes g, Nat.one_mul]
        have := rare m (by omega) g
        omega
      · rw [no g,Nat.zero_mul]
        have := usual m (by omega) g
        omega
  exact Nat.le_trans (aux _ (Nat.le_refl _)) (Nat.add_le_add_left (Nat.mul_le_mul_right V count) _)



theorem sumBands {n p U m C L : Nat} (pos : 1≤n) (hu : 1 ≤ U)
    (hn : n ≤ U*U*U) (ub : U*U*U ≤ 8*n)
    (rare : ∀ E, E ≤ B n 2 → removed n U (widthK L*U^4) E →
      interiorRow n p E ≤ 2*C*n^(p+2))
    (usual : ∀ E, E ≤ B n 2 → ¬removed n U (widthK L*U^4) E →
      interiorRow n p E ≤ C*n^(p+1)*U+C*n^(p+1)*m^(p+1)) :
    interiorH n p ≤ constantA C L*scale n p U m := by
  have count := discardedA n U (widthK L) hu hn
  have total := totalInterior _ count rare usual
  apply Nat.le_trans total
  unfold constantA scale
  rw [Nat.add_mul C]
  apply Nat.add_le_add
  · have order : B n 2+1 ≤ n*n := by have := tri n; omega
    apply Nat.le_trans (Nat.mul_le_mul_right _ order)
    have h := Nat.mul_le_mul_left U hu
    rw [Nat.mul_one] at h
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left (C*n^(p+1)) h) (C*n^(p+1)*m^(p+1))))
    apply Nat.le_of_eq
    rw [← Nat.mul_add (C*n^(p+1)),Nat.pow_succ n (p+2),Nat.pow_succ n (p+1)]
    ac_rfl
  · have u5 : U^5 ≤ (8*n)*(U*U) := by
      have hh := Nat.mul_le_mul_right (U*U) ub
      rw [show U^5=U*U*U*(U*U) by
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl]
      exact hh
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u5))
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (n^(p+3))
      (Nat.le_add_right (U*U) (m^(p+1)))))
    apply Nat.le_of_eq
    rw [Nat.pow_succ n (p+2)]
    ac_rfl


/-- No extremal assumption. All holes above the integral reference
    marks, including every hole in the lower-density sectors. -/
theorem inside34 {p : Nat} (hp : p ≤ 1) : AtMost (fun n => interiorH n p) (smallRate p) := by
  apply lowOrders hp
  refine ⟨constantA (enlarge p C34) (spanL p C34),
    max cutoff34 (max (cutoff 1 p) ((4*(C34+6))^3+1)),?_⟩
  intro n hn
  have pos : 1≤n := by omega
  have b := rootSpec n 3 pos (by decide)
  have bd := rootBounds n 3 pos (by decide)
  rw [show root n 3 ^ 3 = root n 3*root n 3*root n 3 by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul],show 2^3=8 by decide] at bd
  obtain ⟨d,l,w⟩ := forLarge (C:=C34) b (by omega)
  apply sumBands pos b.1 bd.1 bd.2
  · intro E _ _
    exact coarse hp (by omega)
  · intro E _ good
    have cap := (interior good (w _) d).2
    have := tri n
    have t : 41*n≤C34*n := Nat.mul_le_mul_right _ (by decide)
    exact bandFine hp (by omega) b l (by omega) (by omega) good (w _)

theorem insideTriangles :
    AtMost (fun n => interiorH n 0) (fun n => n^3*(root n 3*root n 3)) := inside34 (by decide)

theorem insideFours :
    AtMost (fun n => interiorH n 1) (fun n => n^4*(root n 3*root n 3)) := inside34 (by decide)

theorem recoverAll {n p : Nat} (ext : Canonical n (p+3)) :
    interiorH n p = H n (p+3) := by
  apply sumEq
  intro E
  exact equalHoles ext

end GP.Digits.Next
