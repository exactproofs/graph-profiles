import Lengths
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem bin3 (n : Nat) : 6*B n 3+3*n^2=n^3+2*n := by
  have z := point n 2
  rw [pascal,show 2+1=3 by rfl,Nat.succ_mul n] at z
  have m := congrArg (fun x => n*x) (tri n)
  dsimp only at m
  rw [Nat.mul_add,Nat.mul_left_comm n 2] at m
  have h := tri n
  rw [Nat.pow_succ n 2,Nat.pow_two, Nat.mul_assoc n n n]
  omega

theorem bin4 (n : Nat) : 24*B n 4+6*n^3+6*n=n^4+11*n^2 := by
  have z := point n 3
  rw [pascal,show 3+1=4 by rfl,Nat.succ_mul n] at z
  have m := congrArg (fun x => n*x) (bin3 n)
  dsimp only at m
  simp only [Nat.mul_add,Nat.mul_left_comm n 6,Nat.mul_left_comm n 3,Nat.mul_left_comm n 2,
    show n*n^2=n^3 by rw [Nat.mul_comm,Nat.pow_succ n 2],show n*n^3=n^4 by rw [Nat.mul_comm,Nat.pow_succ n 3],
    ←Nat.pow_two] at m
  have := bin3 n
  omega

theorem bin5 (n : Nat) : 120*B (n+1) 5+5*n^4+6*n=n^5+5*n^3+5*n^2 := by
  have z := point n 4
  rw [show 4+1=5 by rfl,Nat.succ_mul n] at z
  have m := congrArg (fun x => n*x) (bin4 n)
  dsimp only at m
  simp only [Nat.mul_add,Nat.mul_left_comm n 24,Nat.mul_left_comm n 6,Nat.mul_left_comm n 11,
    show n*n^2=n^3 by rw [Nat.mul_comm,Nat.pow_succ n 2],show n*n^3=n^4 by rw [Nat.mul_comm,Nat.pow_succ n 3],
    show n*n^4=n^5 by rw [Nat.mul_comm,Nat.pow_succ n 4],←Nat.pow_two] at m
  have := bin4 n
  omega

theorem polynomial {n : Nat} (hn : 2≤n) :
    60*F n 3+5*n^4+3*n^5+42*n = 10*area n+10*n^3+40*n^2+60 := by
  have z := areaIdentity hn
  have t := tri n
  have h := bin5 n
  have m := congrArg (fun x => x*n^3) (tri n)
  dsimp only at m
  rw [Nat.add_mul,Nat.mul_assoc,show n*n^3=n^4 by rw [Nat.mul_comm,Nat.pow_succ n 3],
    show n*n*n^3=n^5 by rw [←Nat.pow_two,←Nat.pow_add]] at m
  rw [←Nat.pow_two] at t
  omega

end GP.Tri
