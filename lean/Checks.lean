import Triangle
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


theorem sparseExample : Covers (Row 300 20000 3) 270000 1063333 := by
  intro q hq h
  apply triangleInterval _ _ q (by decide) (by have := tri 300;omega)
  · refine ⟨1,by decide,fun t _ => ⟨1,200,100,by decide,by decide,?_⟩⟩
    dsimp only
    have e : elem (List.replicate 1 200 ++ [100]) 2=20000 := by decide
    have c3 : elem (List.replicate 1 200 ++ [100]) 3=0 := by decide
    rw [e,c3]
    refine ⟨by decide,by decide,?_,?_⟩
    · simp
    · have h' := Nat.mul_le_mul_left t hq
      simp only [Nat.one_mul,Nat.zero_add]
      exact Nat.le_trans h' (Nat.le_add_right _ _)
  · unfold BelowUpper
    have m : 6*(q+3*(300*300)) ≤ 6*(1063333+3*(300*300)) := by omega
    exact Nat.le_trans (Nat.mul_le_mul m m) (by decide)

theorem knotExample : Covers (Row 180 8100 3) 97200 246000 := by
  intro q hq h
  apply triangleInterval _ _ q (by decide) (by have := tri 180;omega)
  · refine ⟨1,by decide,fun t _ => ⟨1,90,90,by decide,by decide,?_⟩⟩
    dsimp only
    have e : elem (List.replicate 1 90 ++ [90]) 2=8100 := by decide
    have c3 : elem (List.replicate 1 90 ++ [90]) 3=0 := by decide
    rw [e,c3]
    refine ⟨by decide,by decide,?_,?_⟩
    · simp
    · have h' := Nat.mul_le_mul_left t hq
      simp only [Nat.one_mul,Nat.zero_add]
      exact Nat.le_trans h' (Nat.le_add_right _ _)
  · unfold BelowUpper
    have m : 6*(q+3*(180*180)) ≤ 6*(246000+3*(180*180)) := by omega
    exact Nat.le_trans (Nat.mul_le_mul m m) (by decide)

theorem denseExample : Covers (Row 300 30000 3) 1270000 2179000 := by
  intro q hq h
  apply triangleInterval _ _ q (by decide) (by have := tri 300;omega)
  · refine ⟨2,by decide,fun t _ => ⟨1,100,100,by decide,by decide,?_⟩⟩
    dsimp only
    have e : elem (List.replicate 2 100 ++ [100]) 2=30000 := by decide
    have c3 : elem (List.replicate 2 100 ++ [100]) 3=1000000 := by decide
    rw [e,c3]
    refine ⟨by decide,by decide,?_,?_⟩
    · simp
    · have h' := Nat.mul_le_mul_left t hq
      simp only [Nat.one_mul]
      exact Nat.le_trans h' (Nat.le_add_right _ _)
  · unfold BelowUpper
    have m : 6*(q+3*(300*300)) ≤ 6*(2179000+3*(300*300)) := by omega
    exact Nat.le_trans (Nat.mul_le_mul m m) (by decide)

theorem largeBox (a b : Nat)
    (lo : 2^120 ≤ a) (hi : a ≤ 12*(2^120)*(2^120))
    (bl : 2^120 ≤ b) (bh : b ≤ 2*2^120) :
    ∃ G : Graph, G.size = 2^120 ∧ c G.rel G.w 2=2^237 ∧
      c G.rel G.w 3=a ∧ c G.rel G.w 4=b := by
  let target := fun i : Nat => if i=3 then a else b
  have high (j : Nat) (hj : 4 ≤ j) (h : j ≤ 1+3) :
      2^120 ≤ target j ∧ target j ≤ 2*2^120 := by
    have : j=4 := by omega
    subst j;exact ⟨bl,bh⟩
  obtain ⟨G,sz,e,h⟩ := allTargets (2^120) 1 (2^120) (2^237) (2^40) 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) target ⟨lo,hi⟩ high
  exact ⟨G,sz,e,h 3 (by decide) (by decide),h 4 (by decide) (by decide)⟩

end GP.Digits
