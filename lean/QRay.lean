import QSum

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def evalR (p : ℝ × ℝ) (t : ℝ) := p.1 + t*p.2

theorem hit (w : List (ℝ × ℝ)) (h : ∀ p∈w, 0<p.1) :
    (∀ p∈w, 0≤p.2) ∨ ∃ t : ℝ, 0<t ∧ (∀ p∈w, 0≤evalR p t) ∧ ∃ p∈w, evalR p t=0 := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have hp := h p (by simp)
    have hw : ∀ q∈w, 0<q.1 := fun q e => h q (by simp [e])
    have cut (neg : p.2<0) :
        0<p.1/(-p.2) ∧ evalR p (p.1/(-p.2))=0 := by
      refine ⟨div_pos hp (by linarith),?_⟩
      unfold evalR
      field_simp [ne_of_lt neg]
    rcases ih hw with good|⟨t,ht,valid,touch⟩
    · by_cases s : 0≤p.2
      · left; intro q hq;rcases List.mem_cons.mp hq with rfl|e
        · exact s
        exact good _ e
      right
      obtain ⟨u,v⟩ := cut (lt_of_not_ge s)
      refine ⟨_,u,?_,p,by simp,v⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|e
      · exact le_of_eq v.symm
      exact add_nonneg (hw q e).le (mul_nonneg u.le (good q e))
    right
    by_cases already : 0≤evalR p t
    · obtain ⟨q,hq,eq⟩ := touch
      refine ⟨t,ht,?_,q,by simp [hq],eq⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|e
      · exact already
      exact valid r e
    unfold evalR at already
    have neg : p.2<0 := lt_of_not_ge (fun e => already (add_nonneg hp.le (mul_nonneg ht.le e)))
    obtain ⟨u,v⟩ := cut neg
    refine ⟨_,u,?_,p,by simp,v⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · exact le_of_eq v.symm
    by_cases z : 0≤q.2
    · exact add_nonneg (hw q e).le (mul_nonneg u.le z)
    have step : p.1/(-p.2) ≤ t := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (valid q e).trans (add_le_add_left (mul_le_mul_of_nonpos_right step (le_of_not_ge z)) q.1)

theorem direction (a b c d : ℝ) :
    ∃ h j : ℝ, (h≠0 ∨ j≠0) ∧ a*h+b*j=0 ∧ c*h+d*j≤0 := by
  obtain ⟨h,j,ne,e⟩ : ∃ h j : ℝ, (h≠0 ∨ j≠0) ∧ a*h+b*j=0 := by
    by_cases z : a=0
    · exact ⟨1,0,by simp,by simp [z]⟩
    exact ⟨-b,a,.inr z,by ring⟩
  rcases le_total (c*h+d*j) 0 with l|l
  · exact ⟨h,j,ne,e,l⟩
  exact ⟨-h,-j,by simpa using ne,by linarith,by linarith⟩

theorem boundaryHit {x y a b h j : ℝ} (xp : 0<x) (yp : 0<y) (bp : 0<b) (dp : b<a)
    (ne : h≠0 ∨ j≠0) :
    ∃ t : ℝ, 0<t ∧ 0≤x+t*h ∧ 0≤y+t*j ∧
      0≤b+t*(h+j) ∧ b+t*(h+j)≤a ∧
      (x+t*h=0 ∨ y+t*j=0 ∨ b+t*(h+j)=0 ∨ b+t*(h+j)=a) := by
  have g := hit [(x,h),(y,j),(b,h+j),(a-b,-(h+j))] (by simp [xp,yp,bp,sub_pos.mpr dp])
  rcases g with g|⟨t,ht,u,v⟩
  · simp at g; rcases ne with e|e <;> exfalso <;> apply e <;> linarith
  simp [evalR] at u v
  refine ⟨t,ht,u.1,u.2.1,u.2.2.1,by linarith,?_⟩
  rcases v with g|g|g|g
  · exact .inl g
  · exact .inr (.inl g)
  · exact .inr (.inr (.inl g))
  exact .inr (.inr (.inr (by linarith)))
end GP.Q
