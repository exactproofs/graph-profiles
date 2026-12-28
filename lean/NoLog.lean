import Rounding
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


/-- Finite inputs for the lower end of (20) and Proposition 14.
    Empty low branch uses lo = 0. No box, Fit, graph H or bound on
    discarded rows is part of these hypotheses. -/
def Low (n E p U L lo err : Nat) : Prop :=
  lo = 0 ∨ ∃ (u : Word) (a b e : Nat),
    a+b+total id u=n ∧ elem u 2+elem u 1*(a+b)+e=E ∧
    u.length ≤ n ∧ u.length+1 ≤ U ∧
    (∀ x ∈ u, a ≤ x+1 ∧ x ≤ a+1) ∧ e ≤ a*b+n ∧
    u.length*(n*n) ≤ (u.length+1)*(2*E) ∧
    (u.length+2)*(2*E) ≤ (u.length+1)*(n*n) ∧
    2*n ≤ L*n*n ∧ lo ≤ start u (a+b) e p n+(L*n*n-n)*elem u p+1 ∧
    ∀ q, Row n E (p+3) q → start u (a+b) e p n ≤ q+err

theorem retained {n E p U L lo hi err err' : Nat}
    (hu : 1 ≤ U) (hn : n ≤ U*U*U) (big : cutoff 1 p ≤ n)
    (good : ¬removed n U (widthK L*U^4) E)
    (upper : Covers (Row n E (p+3)) lo hi)
    (endHi : ∀ q, Row n E (p+3) q → q ≤ hi+err')
    (lower : Low n E p U L lo err) : Window n (p+3) E err err' := by
  rcases lower with h|⟨u,a,b,e,sz,ed,cnt,idx,close,round,l,h,wide,touch,bound⟩
  · exact ⟨lo,hi,upper,fun q hq => ⟨by omega,endHi q hq⟩⟩
  obtain ⟨minE,gap⟩ := fromStrips hu hn sz ed cnt idx close round l h good
  let R := fun i : Nat => if i=0 then L*n*n-n else n
  have fit : ∀ i, i ≤ p → total id u ≤ R i := by
    intro i _
    unfold R
    split <;> omega
  have inn := uniformInner n p (a+b) e U L R hu hn (by omega)
    (by intro i h; simp [R,show i≠0 by omega]) (by simp [R];omega) big minE gap
  have cov := boxInterval u _ _ _ _ _ fit inn
  rw [sz,ed] at cov
  exact ⟨_,_,meet cov upper touch,fun q hq => ⟨bound q hq,endHi q hq⟩⟩

theorem upperA {n p L U X V : Nat} (bad : Nat → Prop)
    (count : sum (fun E => flag (bad E)) (B n 2+1) ≤ X)
    (rare : ∀ E, E ≤ B n 2 → bad E → holes n (p+3) E ≤ V)
    (usual : ∀ E, E ≤ B n 2 → ¬bad E → Window n (p+3) E L U) :
    H n (p+3) ≤ (B n 2+1)*(L+U)+X*V := by
  have aux (m : Nat) (hm : m ≤ B n 2+1) :
      sum (holes n (p+3)) m ≤ m*(L+U)+sum (fun E => flag (bad E)) m * V := by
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
        have := windowBound (usual m (by omega) g)
        omega
  exact Nat.le_trans (aux _ (Nat.le_refl _)) (Nat.add_le_add_left (Nat.mul_le_mul_right V count) _)


def scale (n p U m : Nat) := n^(p+3)*(U*U+m^(p+1))

def inputs (n p U m C L : Nat) :=
  (∀ E, E ≤ B n 2 → removed n U (widthK L*U^4) E →
    Window n (p+3) E (C*n^(p+2)) (C*n^(p+2))) ∧
  (∀ E, E ≤ B n 2 → ¬removed n U (widthK L*U^4) E →
    ∃ lo hi, Covers (Row n E (p+3)) lo hi ∧
      (∀ q, Row n E (p+3) q → q ≤ hi+C*n^(p+1)*m^(p+1)) ∧
      Low n E p U L lo (C*n^(p+1)*U))

def constantA (C L : Nat) := C + (2*widthK L+4)*8*(2*C)

/-- Exact finite form of A, conditional on the path and endpoint
    estimates. The exceptional set is defined by the density, uniformly. -/
theorem noLog {n p U m C L : Nat} (pos : 1 ≤ n) (hu : 1 ≤ U)
    (hn : n ≤ U*U*U) (ub : U*U*U ≤ 8*n) (big : cutoff 1 p ≤ n)
    (base : inputs n p U m C L) :
    H n (p+3) ≤ constantA C L*scale n p U m := by
  have count := discardedA n U (widthK L) hu hn
  have rare (E : Nat) (he : E ≤ B n 2) (rem : removed n U (widthK L*U^4) E) :
      holes n (p+3) E ≤ 2*C*n^(p+2) := by
    have := windowBound (base.1 E he rem)
    rw [Nat.mul_assoc];omega
  have usual (E : Nat) (he : E ≤ B n 2) (ok : ¬removed n U (widthK L*U^4) E) :
      Window n (p+3) E (C*n^(p+1)*U) (C*n^(p+1)*m^(p+1)) := by
    obtain ⟨lo,hi,cov,up,low⟩ := base.2 E he ok
    exact retained hu hn big ok cov up low
  have total := upperA _ count rare usual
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

end GP.Digits
