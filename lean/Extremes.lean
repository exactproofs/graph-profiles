import Rate
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


theorem binDiff {b m : Nat} (h : b ≤ m) (k : Nat) :
    B m (k+1) ≤ B b (k+1) + (m-b)*m^k := by
  induction h with
  | refl => simp
  | @step m h ih =>
    have hh : b ≤ m := h
    rw [pascal,show m.succ-b=m-b+1 by omega,Nat.succ_mul,Nat.succ_eq_add_one]
    have := Examples.bPow m k
    have le := Nat.pow_le_pow_left (show m ≤ m+1 by omega) k
    have := Nat.mul_le_mul_left (m-b) le
    omega

def deficit (R : Relation) (w : Word) := B w.length 2-c R w 2

theorem defStep (R : Relation) (x : Nat) (w : Word) :
    deficit R (x::w) = deficit R w + (w.length-(w.filter (R.edge x)).length) := by
  have := List.length_filter_le (R.edge x) w
  have := cap R w 2
  unfold deficit
  rw [List.length_cons,pascal,b1,edgeCons,show 1+1=2 by rfl]
  omega

theorem defFilter (R : Relation) (f : Nat → Bool) (w : Word) :
    deficit R (w.filter f) ≤ deficit R w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih =>
    rw [List.filter_cons,defStep]
    split
    · rw [defStep]
      apply Nat.add_le_add ih
      have aux (u : Word) :
          (u.filter f).length-((u.filter f).filter (R.edge x)).length ≤
            u.length-(u.filter (R.edge x)).length := by
        induction u with
        | nil => simp
        | cons a u hu =>
          have := List.length_filter_le (R.edge x) u
          cases eq : f a <;> cases ex : R.edge x a <;>
            simp only [List.filter_cons,eq,ex,Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega
      exact aux _
    · omega

theorem denseCost (R : Relation) (w : Word) (k : Nat) :
    B w.length (k+2) ≤ c R w (k+2)+deficit R w*w.length^k := by
  induction k generalizing w with
  | zero =>
    have := cap R w 2
    unfold deficit
    simp only [Nat.pow_zero,Nat.mul_one,show 0+2=2 by rfl]
    omega
  | succ k ih =>
    induction w with
    | nil => simp
    | cons x w iw =>
      let v := w.filter (R.edge x)
      have le : v.length ≤ w.length := List.length_filter_le _ _
      have cnt := binDiff le (k+1)
      have low := Nat.le_trans cnt (Nat.add_le_add_right
        (Nat.le_trans (ih v) (Nat.add_le_add_left (Nat.mul_le_mul
          (defFilter R (R.edge x) w) (Nat.pow_le_pow_left le k)) _)) _)
      have a := Nat.mul_le_mul_left (deficit R w)
        (Nat.mul_le_mul_right (w.length+1) (Nat.pow_le_pow_left (show w.length ≤ w.length+1 by omega) k))
      rw [Nat.mul_succ,← Nat.pow_succ,← Nat.pow_succ,Nat.mul_add] at a
      have b := Nat.mul_le_mul_left (w.length-v.length)
        (Nat.pow_le_pow_left (show w.length ≤ w.length+1 by omega) (k+1))
      rw [List.length_cons,pascal,cons,defStep,Nat.add_mul]
      change B w.length _ + B w.length _ ≤
        c R w _ + c R v _ + (deficit R w * (w.length+1)^(k+1) +
         (w.length-v.length)*(w.length+1)^(k+1))
      simp only [Nat.succ_eq_add_one] at a
      change B w.length (k+2+1) ≤ c R w (k+2+1)+deficit R w*w.length^(k+1) at iw
      change B w.length (k+2+1) + B w.length (k+1+1) ≤ c R w (k+2+1) + c R v (k+2) + _
      omega

theorem sparseCost (R : Relation) (w : Word) (k : Nat) :
    c R w (k+2) ≤ c R w 2*w.length^k := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have le := List.length_filter_le (R.edge x) w
    have cnt := Nat.le_trans (cap R _ (k+1)) (Examples.bPow (w.filter (R.edge x)).length _)
    rw [Nat.pow_succ,Nat.mul_comm] at cnt
    rw [List.length_cons,cons,edgeCons,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
      (Nat.le_trans cnt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))


theorem outskirts {n E p C : Nat} (he : 2*E ≤ C*n ∨ n*n ≤ 2*E+C*n) (hc : 1≤C)
    (hn : 1≤n) : Window n (p+3) E (C*n^(p+2)) (C*n^(p+2)) := by
  have pos : 0<C*n^(p+2) := Nat.mul_pos hc (Nat.pow_pos hn)
  have eg := tri n
  rcases he with sparse|dense
  · refine ⟨1,0,fun _ l h => by omega,fun q hq => ⟨by omega,?_⟩⟩
    obtain ⟨G,sz,e,t⟩ := hq
    have le := sparseCost G.rel G.w (p+1)
    change G.w.length = n at sz
    rw [sz,e,show p+1+2=p+3 by rfl,t] at le
    rw [Nat.zero_add,Nat.pow_succ n (p+1),Nat.mul_comm (n^(p+1)),← Nat.mul_assoc]
    exact Nat.le_trans le (Nat.mul_le_mul_right _ (by omega))
  · by_cases z : B n (p+3) = 0
    · exact ⟨1,0,fun _ l h => by omega,fun q hq => by have := rowCap hq;omega⟩
    refine ⟨B n (p+3),B n (p+3)-1,?_,fun q hq => ⟨?_,by have := rowCap hq;omega⟩⟩
    · intro q hl hu;omega
    · obtain ⟨G,sz,e,t⟩ := hq
      have le := denseCost G.rel G.w (p+1)
      change G.w.length = n at sz
      unfold deficit at le
      rw [sz,e,show p+1+2=p+3 by rfl,t] at le
      rw [Nat.pow_succ n (p+1),Nat.mul_comm (n^(p+1)),← Nat.mul_assoc]
      exact Nat.le_trans le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

end GP.Digits
