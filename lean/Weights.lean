import Rate
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


theorem weightStep (m : Nat) (u : Word) (minPart : ∀ x∈u, m≤x) (j : Nat) :
    (u.length-j)*m*elem u j ≤ (j+1)*elem u (j+1) := by
  induction u generalizing j with
  | nil => simp
  | cons x u ih =>
    have tail : ∀ y∈u, m≤y := fun y h => minPart y (by simp [h])
    have hx : m≤x := minPart x (by simp)
    cases j with
    | zero =>
      have t := ih tail 0
      simp only [List.length_cons,Nat.sub_zero,elemZero,Nat.mul_one,Nat.one_mul,
        show 0+1=1 by rfl,Nat.succ_mul] at t ⊢
      rw [show elem (x::u) 1=elem u 1+x by rw [first,first,total];rfl]
      omega
    | succ j =>
      have t := ih tail j
      have t' := ih tail (j+1)
      have a := Nat.mul_le_mul_right (elem u (j+1)) (Nat.mul_le_mul_right m
        (show u.length-j ≤ (u.length-(j+1))+1 by omega))
      rw [Nat.succ_mul,Nat.add_mul] at a
      have b := Nat.mul_le_mul_right (elem u (j+1)) hx
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub,elemStep x u j,
         elemStep x u (j+1),Nat.mul_add,Nat.mul_add (j+1+1)]
      have t2 := Nat.mul_le_mul_left x t
      rw [← Nat.mul_assoc x _ (elem u _),Nat.mul_comm x (_*m),Nat.mul_assoc,
        Nat.mul_left_comm x (j+1)] at t2
      rw [Nat.succ_mul (j+1) (x*_)]
      omega

def factorW (p : Nat) := 2*(p+2)*(p+1)
def costW (p : Nat) := (factorW p)^p

theorem weightPower {n p m : Nat} {u : Word} (sz : n ≤ 2*(u.length+2)*m)
    (many : p ≤ u.length) (minPart : ∀ x∈u, m≤x) :
    n^p ≤ costW p*elem u p := by
  have aux (j : Nat) (hj : j≤p) : n^j ≤ (factorW p)^j*elem u j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have s : u.length+2 ≤ (p+2)*(u.length-j) := by
        have h := Nat.mul_le_mul_left (p+1) (show 1 ≤ u.length-j by omega)
        rw [Nat.mul_one] at h
        rw [Nat.succ_mul]
        omega
      have v : n ≤ 2*(p+2)*((u.length-j)*m) := by
        rw [← Nat.mul_assoc,Nat.mul_assoc 2]
        exact Nat.le_trans sz (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 s))
      have w : n*elem u j ≤ factorW p*elem u (j+1) := by
        have le := Nat.mul_le_mul_right (elem u j) v
        rw [Nat.mul_assoc] at le
        have t := Nat.le_trans (weightStep m u minPart j)
          (Nat.mul_le_mul_right _ (show j+1 ≤ p+1 by omega))
        unfold factorW
        rw [Nat.mul_assoc]
        exact Nat.le_trans le (Nat.mul_le_mul_left _ t)
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right n prev)
      rw [Nat.mul_assoc,Nat.mul_comm (elem u j)]
      exact Nat.mul_le_mul_left _ w
  exact aux p (Nat.le_refl _)

theorem weightData {n p a b : Nat} {u : Word} (sz : a+b+total id u=n)
    (many : p ≤ u.length) (big : 6*(u.length+2) ≤ n) (last : b ≤ a+1)
    (near : ∀ x∈u, a≤x+1 ∧ x≤a+1) : n^p ≤ costW p*elem u p := by
  have bound : total id u ≤ u.length*(a+1) := by
    clear sz many big
    induction u with
    | nil => simp [total]
    | cons x v ih =>
      have tm := ih (fun y h => near y (by simp [h]))
      have xx := (near x (by simp)).2
      rw [total,List.length_cons,Nat.succ_mul]
      change total id v+x ≤ _
      omega
  have t : n ≤ (u.length+2)*(a+1) := by
    rw [Nat.add_mul]
    omega
  have a3 : 3≤a := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul_left (u.length+2) (show a+1≤3 by omega)
    omega
  apply weightPower (m:=a-1) _ many (fun x hx => by have := (near x hx).1;omega)
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.le_trans t (Nat.mul_le_mul_left _ (by omega))


theorem overhead {n : Nat} {u : Word} (sz : total id u ≤ n) (hn : 1 ≤ n) (p : Nat) :
    conv (elem u) (fun _ => n) p ≤ (p+1)*n^(p+1) := by
  have one (j : Nat) : elem u j ≤ n^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.le_trans (elemRatio u j) (Nat.mul_le_mul sz ih)
  induction p with
  | zero => simp [conv]
  | succ p ih =>
    rw [convStep,Nat.succ_mul]
    have h := Nat.mul_le_mul_right n (one (p+1))
    have h' := Nat.mul_le_mul_left ((p+1)*n^(p+1)) hn
    rw [Nat.mul_one,Nat.mul_assoc,← Nat.pow_succ] at h'
    change elem u (p+1)*n + conv (elem u) (fun _ => n) p ≤ _
    simp only [Nat.succ_eq_add_one] at h' ⊢
    rw [Nat.pow_succ n (p+1)] at h' ⊢
    omega

def spanL (p C : Nat) := C*costW p+2

theorem reach {n p z C : Nat} (hn : 1 ≤ n) (w : n^p ≤ costW p*z) :
    C*n^(p+2) ≤ (spanL p C*n*n-n)*z := by
  have a : n ≤ n*n := by simpa using Nat.mul_le_mul_left n hn
  have t : C*costW p*(n*n) ≤ spanL p C*n*n-n := by
    unfold spanL
    rw [Nat.mul_assoc (C*costW p+2),Nat.add_mul]
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ t)
  rw [Nat.pow_succ n (p+1),Nat.pow_succ n p]
  apply Nat.le_trans (Nat.mul_le_mul_left C (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n w)))
  apply Nat.le_of_eq
  ac_rfl

end GP.Digits
