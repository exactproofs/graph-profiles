import Density
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem compareSums {f g : Nat → Nat} (z : Nat) (w r s : Nat)
    (anti : ∀ a b, a≤b → b≤w*z → f b ≤ f a)
    (sample : ∀ i, i≤z → r*g i ≤ f (w*i) ∧ f (w*i) ≤ r*g i+s) :
    w*r*sum g z ≤ sum f (w*z)+w*r*g 0 ∧
    sum f (w*z) ≤ w*r*sum g z+w*z*s := by
  suffices all : ∀ i, i≤z →
      w*r*sum g i+w*r*g i ≤ sum f (w*i)+w*r*g 0 ∧
      sum f (w*i) ≤ w*r*sum g i+w*i*s by
    have := all z (Nat.le_refl _);omega
  intro i hi
  induction i with
  | zero => simp [sum]
  | succ i ih =>
    have prev := ih (by omega)
    have cap := Nat.mul_le_mul_left w hi
    have L : w*(r*g (i+1)) ≤ sum (fun j => f (w*i+j)) w := by
      rw [←sumConst]
      apply sumLe
      intro j hj
      exact Nat.le_trans (sample (i+1) hi).1
        (anti _ _ (by rw [Nat.mul_succ];omega) cap)
    have U : sum (fun j => f (w*i+j)) w ≤ w*(r*g i+s) := by
      rw [←sumConst w (r*g i+s)]
      apply sumLe
      intro j hj
      exact Nat.le_trans (anti _ _ (by omega) (by rw [Nat.mul_succ] at cap;omega))
        (sample i (by omega)).2
    rw [Nat.mul_add,←Nat.mul_assoc] at U
    rw [←Nat.mul_assoc] at L
    rw [sum,Nat.mul_succ w i,sumSpan,Nat.mul_add,Nat.add_mul]
    omega

theorem areaComparison {t n : Nat} (ht : 1≤t) (hn : 2≤n) :
    t^5*area n ≤ area (t*n)+t^5*n^3 ∧
    area (t*n) ≤ t^5*area n+t^5*(39*n^3) := by
  have nt : 2≤t*n := Nat.le_trans hn (by simpa using Nat.mul_le_mul_right n ht)
  obtain ⟨le,stop⟩ := multiplyGrid (n:=n) ht
  have grid := compareSums (f:=slack (t*n)) (g:=slack n) (B n 2) (t^2) (t^3) (t^3*(18*n))
    (fun _ _ h e => slackMono nt (Nat.le_trans e le) h) (fun _ g => slackScale hn g ht)
  have ex : t^2*t^3=t^5 := (Nat.pow_add t 2 3).symm
  rw [ex] at grid
  unfold area
  have one := sumMono (slack (t*n)) le
  have zero := Nat.mul_le_mul_left (t^5) (show slack n 0≤n^3 by unfold slack;omega)
  refine ⟨by omega,?_⟩
  have last := (slackScale hn (Nat.le_refl (B n 2)) ht).2
  have close : slack (t*n) (t^2*B n 2) ≤ t^3*(21*n^2) := by
    have sn : n≤n^2 := by rw [Nat.pow_two];simpa using Nat.mul_le_mul_left n (show 1≤n by omega)
    apply Nat.le_trans last
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by have := lastSlack hn;omega)
  obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le le
  have h : sum (fun j => slack (t*n) (t^2*B n 2+j)) r ≤ (t^2*n)*(t^3*(21*n^2)) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show r≤t^2*n by omega))
    rw [←sumConst r (t^3*(21*n^2))]
    apply sumLe
    intro j hj
    exact Nat.le_trans (slackMono nt (by omega) (by omega)) close
  have cmp : t^2*B n 2*(t^3*(18*n)) ≤ 18*(t^5*n^3) := by
    have bd : B n 2 ≤ n^2 := by have := tri n;rw [Nat.pow_two];omega
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (t^2) bd))
    apply Nat.le_of_eq
    rw [←ex,Nat.pow_succ n 2];ac_rfl
  rw [show t^2*n*(t^3*(21*n^2)) = 21*(t^5*n^3) by rw [←ex,Nat.pow_succ n 2];ac_rfl] at h
  rw [rr,sumSpan,Nat.mul_left_comm (t^5) 39]
  omega

end GP.Tri
