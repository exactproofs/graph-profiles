import Higher
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


theorem narrow (P : Nat → Prop) (M w : Nat)
    (h : ∀ a b, a < M → b < M → P a → P b → b ≤ a+w) :
    sum (fun i => flag (P i)) M ≤ w+1 := by
  induction M generalizing w with
  | zero => simp [sum]
  | succ M ih =>
    rw [sum]
    by_cases p : P M
    · rw [yes p]
      by_cases hw : w=0
      · subst w
        have aux := sumLe (f:=fun i => flag (P i)) (g:=fun _ => 0) M
          (by
            intro i hi
            have nn : ¬P i := fun pi => Nat.not_le_of_lt hi (h i M (by omega) (by omega) pi p)
            exact Nat.le_of_eq (no nn))
        rw [sumConst,Nat.mul_zero] at aux
        omega
      · have rec := ih (w-1) (by
          intro a b ha hb pa _
          have := h a M (by omega) (by omega) pa p
          omega)
        omega
    · rw [no p,Nat.add_zero]
      exact ih w (fun a b ha hb => h a b (by omega) (by omega))

/-- The knot with index i is i/(i+1). Both inequalities include equality.
    W measures the half-width in units of twice the edge count. -/
def strip (n W i E : Nat) : Prop :=
  (i+1)*(2*E) ≤ i*(n*n)+(i+1)*W ∧ i*(n*n) ≤ (i+1)*(2*E)+(i+1)*W

def top (n U E : Nat) : Prop := U*(n*n) ≤ (U+1)*(2*E)

def removed (n U W : Nat) := exceptional (top n U) (strip n W) (U+1)

theorem oneStrip (n W i M : Nat) :
    sum (fun E => flag (strip n W i E)) M ≤ W+1 := by
  apply narrow
  intro a b _ _ ha hb
  obtain ⟨_,h⟩ := ha
  obtain ⟨k,_⟩ := hb
  apply cancelPos (show 0<(i+1)*2 by omega)
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
  rw [Nat.mul_left_comm (i+1) 2 W]
  omega

theorem topCount (n U : Nat) (_hu : 1 ≤ U) (hn : n ≤ U*U*U) :
    sum (fun E => flag (top n U E)) (B n 2+1) ≤ U^5+1 := by
  apply narrow
  intro a b _ hb ha _
  unfold top at ha
  have hh := Nat.mul_le_mul_left (U+1) (show 2*b ≤ n*n by have := tri n; omega)
  rw [Nat.succ_mul U (n*n)] at hh
  have nn : n*n ≤ (U+1)*(2*U^5) := by
    apply Nat.le_trans (Nat.mul_le_mul hn hn)
    have h : U*U*U*(U*U*U)=U*U^5 := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
    rw [h]
    exact Nat.mul_le_mul (by omega) (by omega)
  apply cancelPos (show 0<(U+1)*2 by omega)
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem unionUniform (tail : Nat → Prop) (band : Nat → Nat → Prop) (S M V W : Nat)
    (ht : sum (fun E => flag (tail E)) M ≤ V)
    (hs : ∀ i, i < S → sum (fun E => flag (band i E)) M ≤ W) :
    sum (fun E => flag (exceptional tail band S E)) M ≤ V+S*W := by
  induction S with
  | zero =>
    simp only [exceptional,Nat.not_lt_zero,false_and,exists_false,or_false,Nat.zero_mul,Nat.add_zero]
    exact ht
  | succ S ih =>
    have prev := ih (fun i hi => hs i (by omega))
    have part := hs S (by omega)
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply Nat.le_trans _ (Nat.add_le_add prev part)
    rw [sumAdd]
    apply sumLe
    intro E _
    by_cases h : exceptional tail band (S+1) E
    · rw [yes h]
      have alt : exceptional tail band S E ∨ band S E := by
        rcases h with t | ⟨i,hi,e⟩
        · exact Or.inl (Or.inl t)
        by_cases q : i=S
        · exact Or.inr (q ▸ e)
        exact Or.inl (Or.inr ⟨i,by omega,e⟩)
      rcases alt with a|a <;> rw [yes a] <;> omega
    · rw [no h];omega

theorem discardedA (n U K : Nat) (hu : 1 ≤ U) (hn : n ≤ U*U*U) :
    sum (fun E => flag (removed n U (K*U^4) E)) (B n 2+1) ≤ (2*K+4)*U^5 := by
  have h := unionUniform (top n U) (strip n (K*U^4)) (U+1) (B n 2+1)
    (U^5+1) (K*U^4+1) (topCount n U hu hn) (fun i _ => oneStrip _ _ _ _)
  apply Nat.le_trans h
  have m := Nat.mul_le_mul_right (K*U^4+1) (show U+1 ≤ 2*U by omega)
  have w : U ≤ U^5 := by
    rw [Nat.pow_succ]
    have h := Nat.mul_le_mul_right U (show 1 ≤ U^4 from Nat.pow_pos hu)
    simpa using h
  rw [Nat.mul_add (2*U),Nat.mul_one,show 2*U*(K*U^4) = 2*(K*U^5) by
    rw [Nat.pow_succ U 4];ac_rfl] at m
  rw [Nat.add_mul (2*K) 4,Nat.mul_assoc]
  omega

end GP.Digits
