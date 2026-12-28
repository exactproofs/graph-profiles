import SecondTerm
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem bipartite100 : Row 100 2500 3 0 := by
  have p : Point 100 0 2500 50 50 [] 0 :=
    ⟨⟨rfl,rfl,by decide,by simp⟩,by decide,by decide,by decide⟩
  exact pointRow p 0

theorem balanced100 : Row 100 3750 3 62500 := by
  have p : Point 100 2 3750 25 25 [25,25] 0 :=
    ⟨⟨rfl,rfl,by decide,by simp⟩,by decide,by decide,by decide⟩
  have g := pointRow p 0
  rw [show elem [25,25,25,25] (0+3)-0*elem [25,25] (0+1)=62500 by decide] at g
  exact g

theorem area100 : 3281250000 ≤ area 100 ∧ area 100 ≤ 4950000000 := by
  have cap : B 100 2=4950 := by
    have := tri 100
    omega
  have low := (minSpec (n:=100) (E:=2500) (by decide) (by omega)).2 _ bipartite100
  have high := (minSpec (n:=100) (E:=3750) (by decide) (by omega)).2 _ balanced100
  have a : 1000000≤slack 100 2500 := by unfold slack;omega
  have b : 625000≤slack 100 3750 := by unfold slack;omega
  have x : 2500*1000000≤sum (slack 100) 2500 := by
    rw [←sumConst 2500 1000000]
    apply sumLe
    intro i hi
    exact Nat.le_trans a (slackMono (by decide) (by omega) (by omega))
  have y : 1250*625000≤sum (fun i => slack 100 (2500+i)) 1250 := by
    rw [←sumConst 1250 625000]
    apply sumLe
    intro i hi
    exact Nat.le_trans b (slackMono (by decide) (by omega) (by omega))
  unfold area
  constructor
  · apply Nat.le_trans _ (sumMono _ (show 2500+1250≤B 100 2 by omega))
    rw [sumSpan]
    omega
  rw [cap,show 4950000000=4950*1000000 by decide,←sumConst 4950 1000000]
  apply sumLe
  intro i _
  unfold slack
  exact Nat.sub_le _ _

theorem volumeTest : 4≤volume 1000 ∧ volume 1000≤33 := by
  obtain ⟨lo,hi⟩ := area100
  obtain ⟨h,n⟩ := volumeSpec 1000
  constructor
  · apply Nat.le_of_not_gt
    intro bad
    apply n
    intro m hm
    have cross := between (n:=100) (by decide) hm
    have s := Nat.mul_le_mul_left (m^5) lo
    rw [Nat.mul_left_comm (m^5) 10, Nat.mul_comm (m^5) (10*100^3)] at cross
    rw [Nat.mul_comm (m^5) 3281250000] at s
    have mono := Nat.mul_le_mul_right (m^5) (show 60*(volume 1000+1)+3*1000≤3240 by omega)
    omega
  have c := h 100 (by decide)
  omega

end GP.Tri
