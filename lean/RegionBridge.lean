import ProfileBridge
import Scope
namespace Audit
open GP.Affine GP.Affine.Boundary GP.Profiles
set_option autoImplicit false
set_option maxHeartbeats 2800000

theorem fallingEq (k : ℕ) (x : ℝ) : Paper.falling k x = prodP k x := by
  induction k with
  | zero => rfl
  | succ k h => rw [Paper.falling, prodP, h]

theorem ordinateEq (k j : ℕ) (x : ℝ) : Paper.ordinate k j x = curve k j x := by
  rw [Paper.ordinate,fallingEq,normalizedCurve]
  rfl

theorem region : Paper.Region := by
  intro d hd q y
  change (q,y) ∈ profiles d ↔ _
  by_cases e : q = 1
  · subst q
    rw [extreme_one d hd]
    simp
  rw [profiles_band d hd]
  have hk : 1 ≤ d - 2 := by omega
  change (q ∈ Set.Icc (0:ℝ) 1 ∧ bottom (d-2) q ≤ y ∧ y ≤ upper (d-2) q) ↔ _
  constructor
  · rintro ⟨hq,hb,hu⟩
    have lt := lt_of_le_of_ne hq.2 e
    obtain ⟨j,x,hx,he⟩ := stripCover hq.1 lt
    refine Or.inr ⟨hq.1,lt,?_,j,x,hx,?_,?_⟩
    · simpa only [upper, Nat.sub_add_cancel (by omega : 2 ≤ d)] using hu
    · exact (abscissaEq j x).symm.trans he
    · rw [ordinateEq,← lower_curve hk hx,he]
      simpa only [bottom,if_pos lt] using hb
  · rintro (⟨he,_⟩|⟨l,h,u',j,x,hx,he,lo⟩)
    · exact (e he).elim
    refine ⟨⟨l,h.le⟩,?_,?_⟩
    · have eq : abscissa j x = q := (abscissaEq j x).trans he
      rw [bottom,if_pos h,← eq,lower_curve hk (show x ∈ strip j from hx)]
      rwa [ordinateEq] at lo
    · simpa only [upper, Nat.sub_add_cancel (by omega : 2 ≤ d)] using u'
end Audit
