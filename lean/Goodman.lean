import Width
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


def stretch : Word → Word
 | [] => []
 | a::u => List.replicate a a ++ stretch u

theorem catTotal (f : Nat → Nat) (u v : Word) :
    total f (u++v) = total f u + total f v := by
  induction u with
  | nil => simp [total]
  | cons a u ih => rw [List.cons_append,total,total,ih];omega

theorem repTotal (f : Nat → Nat) (k a : Nat) :
    total f (List.replicate k a) = k*f a := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [List.replicate_succ,total,ih,Nat.succ_mul]

theorem moments (u : Word) : (stretch u).length=total id u ∧
    total id (stretch u)=sq u ∧ sq (stretch u)=cubes u := by
  induction u with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a u ih =>
    obtain ⟨l,e,h⟩ := ih
    unfold sq cubes at *
    simp only [stretch,List.length_append,List.length_replicate,catTotal,repTotal,total,
      l,e,h,id_eq]
    rw [show a*(a*a)=a*a*a by ac_rfl];omega

theorem inequality (u : Word) (N X : Nat) (sz : total id u=N) (edge : 2*elem u 2=X) :
    2*(X*X) ≤ 6*(N*elem u 3)+X*(N*N) := by
  have hh := cauchy (stretch u)
  obtain ⟨l,e,h⟩ := moments u
  rw [l,e,h,sz] at hh
  have nw := newton u
  have a := squares u
  rw [sz,edge] at a
  rw [sz] at nw
  have b := congrArg (fun z => 2*(N*z)) nw
  dsimp only at b
  rw [Nat.mul_add N,Nat.mul_add N (3*(N*elem u 2)),Nat.mul_add 2,Nat.mul_add 2 (N*_),
    show 2*(N*(3*elem u 3)) = 6*(N*elem u 3) by ac_rfl,
    show 2*(N*(N*N*N)) = 2*((N*N)*(N*N)) by ac_rfl,
    show 2*(N*(3*(N*elem u 2)))=3*((2*elem u 2)*(N*N)) by ac_rfl,edge] at b
  have c := squared X (sq u)
  rw [a] at c
  have f := congrArg (fun z => X*z) a
  dsimp only at f
  rw [Nat.mul_add] at f
  omega

theorem goodScale {k n E q : Nat} {u : Word} (hk : 0<k)
    (sz : total id u=k*n) (ed : k*k*E ≤ elem u 2)
    (dense : n*n ≤ 4*E)
    (tr : (6*n+1)*(elem u 3+k*k*k*(3*(n*n))) ≤ (6*n+1)*(k*k*k*q)+k*k*k) :
    AboveGoodman n E q := by
  let N := k*n
  let X := 2*elem u 2
  let Y := k*k*(2*E)
  have ys : Y ≤ X := by unfold Y X;rw [Nat.mul_left_comm];omega
  have yl : N*N ≤ 2*Y := by
    unfold N Y
    rw [show k*n*(k*n)=k*k*(n*n) by ac_rfl,
      show 2*(k*k*(2*E))=k*k*(4*E) by change 2*(k*k*(2*E))=k*k*(2*2*E);ac_rfl]
    exact Nat.mul_le_mul_left _ dense
  have cmp : 2*(Y*Y) ≤ 6*(N*elem u 3)+Y*(N*N) := by
    have old := inequality u N X sz rfl
    have mx := Nat.mul_le_mul_right X ys
    have t := Nat.mul_le_mul_left (X-Y) yl
    have ex : X-Y+Y=X := Nat.sub_add_cancel ys
    have a := congrArg (fun z => z*(N*N)) ex
    have b := congrArg (fun z => z*Y) ex
    dsimp only at a b
    rw [Nat.add_mul] at a b
    rw [Nat.mul_left_comm (X-Y) 2] at t
    rw [Nat.mul_comm X Y] at b
    omega
  let K := k*k*k
  let D := k*K
  let P := elem u 3+K*(3*(n*n))
  -- Use the full factor 6*n+1 before cancellation to retain strict slack.
  have δ : (6*n+1)*(6*n*P) ≤ (6*n+1)*(6*n*(K*q))+6*n*K := by
    have h := Nat.mul_le_mul_left (6*n) tr
    rw [Nat.mul_add (6*n) ((6*n+1)*_),Nat.mul_left_comm (6*n) (6*n+1),
        Nat.mul_left_comm (6*n) (6*n+1)] at h
    exact h
  let F := 6*n+1
  have eq : k*(6*n*P) = 6*(N*elem u 3)+D*(18*(n*n*n)) := by
    unfold P
    rw [Nat.mul_add (6*n),Nat.mul_add k]
    congr 1
    · unfold N;ac_rfl
    · unfold D;change _ = k*K*(6*3*(n*n*n));ac_rfl
  have m := Nat.mul_le_mul_left k δ
  rw [Nat.mul_add k (F*_),
      Nat.mul_left_comm k F,Nat.mul_left_comm k F,eq,
      show k*(6*n*(K*q))=D*(6*(n*q)) by unfold D;ac_rfl,
      show k*(6*n*K)=6*n*D by unfold D;ac_rfl] at m
  rw [show Y*Y=D*((2*E)*(2*E)) by unfold Y D K;ac_rfl,
      show Y*(N*N)=D*((2*E)*(n*n)) by unfold Y N D K;ac_rfl] at cmp
  have b := Nat.mul_le_mul_left F cmp
  rw [Nat.mul_add F] at b m
  rw [Nat.mul_left_comm F 2] at b
  have pos : 0<D := Nat.mul_pos hk (Nat.mul_pos (Nat.mul_pos hk hk) hk)
  have bound : 6*n*D < F*D := by unfold F;rw [Nat.succ_mul (6*n)];omega
  unfold AboveGoodman
  apply Classical.byContradiction
  intro err
  have e := Nat.mul_le_mul_left F (Nat.mul_le_mul_left D (Nat.lt_of_not_ge err))
  simp only [Nat.mul_succ,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm D 2,Nat.mul_left_comm F 2] at e
  omega

end GP.Digits
