import Algebra
namespace GP.Tri
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


abbrev Side := Int × Int
def val (p : Side) (m t : Int) := m*p.1 + t*p.2

theorem limitRay (u : List Side) (pos : ∀ p∈u, 0<p.1) :
    (∀ p∈u, 0≤p.2) ∨ ∃ m t : Int, 0<m ∧ 0<t ∧
     (∀ p∈u, 0≤val p m t) ∧ ∃ p∈u, val p m t=0 := by
  induction u with
  | nil => simp
  | cons p u ih =>
    have hp := pos p (by simp)
    have hzero : val p (-p.2) p.1=0 := by unfold val;ipoly
    rcases ih (fun q h => pos q (by simp [h])) with done | ⟨m,t,hm,ht,valid,touch⟩
    · by_cases s : 0≤p.2
      · left; simp [s,done];exact fun a b => done (a,b)
      right
      refine ⟨-p.2,p.1,by omega,hp,?_,p,by simp,hzero⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|e
      · omega
      unfold val
      have := Int.mul_nonneg (show 0≤ -p.2 by omega) (show 0≤q.1 by
        have := pos q (by simp [e]);omega)
      have := Int.mul_nonneg (show 0≤p.1 by omega) (done q e)
      omega
    right
    by_cases already : 0≤val p m t
    · obtain ⟨q,hq,eq⟩ := touch
      exact ⟨m,t,hm,ht,by simp [already,valid];exact fun a b => valid (a,b),q,by simp [hq],eq⟩
    have neg : 0 < -p.2 := by
      unfold val at already
      by_cases good : 0≤p.2
      · have := Int.mul_pos hm hp
        have := Int.mul_nonneg (show 0≤t by omega) good
        omega
      omega
    refine ⟨-p.2,p.1,neg,hp,?_,p,by simp,hzero⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · omega
    have l := Int.mul_nonneg (show 0≤p.1 by omega) (valid q e)
    have r := Int.mul_nonneg (show 0≤ -val p m t by omega)
      (show 0≤q.1 by have := pos q (by simp [e]);omega)
    apply Int.le_of_mul_le_mul_left _ ht
    rw [Int.mul_zero, show t*val q (-p.2) p.1 =
       p.1 * val q m t + -val p m t*q.1 by unfold val;ipoly]
    omega

theorem orient (a b c d : Int) :
   ∃ h j : Int, (h≠0 ∨ j≠0) ∧ a*h+b*j=0 ∧ c*h+d*j≤0 := by
  obtain ⟨h,j,ne,eq⟩ : ∃ h j : Int, (h≠0 ∨ j≠0) ∧ a*h+b*j=0 := by
    by_cases a0 : a=0
    · exact ⟨1,0,by decide,by rw [a0];ipoly⟩
    exact ⟨-b,a,by omega,by ipoly⟩
  by_cases le : c*h+d*j≤0
  · exact ⟨h,j,ne,eq,le⟩
  exact ⟨-h,-j,by omega,by rw [Int.mul_neg,Int.mul_neg];omega,
    by rw [Int.mul_neg,Int.mul_neg];omega⟩

theorem exitRay {x y d b h j : Int} (xp : 0<x) (yp : 0<y) (bp : 0<b) (dp : b<d)
    (ne : h≠0 ∨ j≠0) :
    ∃ m t : Int, 0<m ∧ 0<t ∧ 0≤m*x+t*h ∧ 0≤m*y+t*j ∧
      0≤m*b+t*(h+j) ∧ m*b+t*(h+j)≤m*d ∧
      (m*x+t*h=0 ∨ m*y+t*j=0 ∨ m*b+t*(h+j)=0 ∨ m*b+t*(h+j)=m*d) := by
  have g := limitRay [(x,h),(y,j),(b,h+j),(d-b,-(h+j))] (by simp;omega)
  rcases g with g|⟨m,t,hm,ht,u,v⟩
  · simp at g; omega
  simp [val, Int.mul_sub, Int.mul_neg] at u v
  exact ⟨m,t,hm,ht,by omega⟩
end GP.Tri
