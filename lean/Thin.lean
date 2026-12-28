import Interior
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem bandFine {n p E U : Nat} (hp : p≤1) (big : cutoff34≤n)
    (hu : Root n 3 U) (space : 6*(U+1)≤n) (ceil : cutoff 1 p≤n)
    (high : E+20*n ≤ B n 2)
    (ok : ¬removed n U (widthK (spanL p C34)*U^4) E)
    (wide : C34*n ≤ widthK (spanL p C34)*U^4) :
    interiorRow n p E ≤ enlarge p C34*n^(p+1)*U+
        enlarge p C34*n^(p+1)*root n (p+2)^(p+1) := by
  have hn := Nat.le_trans (by decide : 10≤cutoff34) big
  obtain ⟨z,m⟩ := markerExists (k:=p+1) hn high
  obtain ⟨l,h,cov,lo,zero,up⟩ := sweep hp big high m
  have largeU : 1<U := orderPower (k:=3) (Nat.lt_of_lt_of_le (by omega) hu.2.2)
  have improve : ∃ A, Covers (Row n E (p+3)) A h ∧ A≤z+(p+2)*n^(p+1)*U := by
    cases m with
    | zero low =>
      have sep : ¬strip n (widthK (spanL p C34)*U^4) (p+1) E :=
        fun e => ok (Or.inr ⟨p+1,by omega,e⟩)
      unfold strip at sep
      have cs : 20*n≤widthK (spanL p C34)*U^4 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 20≤C34)) wide
      have c := Nat.mul_le_mul_left (p+1+1) cs
      have z := zero (by
        unfold Layout.NearZero
        rw [Nat.mul_add]
        omega)
      exact ⟨_,cov,by omega⟩
    | positive _ ki _ left right pt le gap =>
      exact linkBox (by omega) hu space ceil ok ki left right pt le gap cov lo
  obtain ⟨A,box,start⟩ := improve
  have cmp : C34 ≤ enlarge p C34 := by unfold enlarge;omega
  have sm : p+2 ≤ C34 := by unfold C34;omega
  exact Nat.le_trans (census m box start up) (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_trans sm cmp)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cmp)))

end GP.Digits.Next
