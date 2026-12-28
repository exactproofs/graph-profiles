import Dilation
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem cap3 (n : Nat) : 6*B n 3≤n^3 := by
  cases n with
  | zero => decide
  | succ n =>
    have h := point n 2
    have := tri n
    have z := Nat.mul_le_mul_left (n+1)
      (Nat.le_trans (show 2*B n 2≤n*n by omega) (Nat.mul_le_mul
        (Nat.le_succ n) (Nat.le_succ n)))
    rw [show (n+1)*((n+1)*(n+1))=(n+1)^3 by rw [Nat.pow_succ,Nat.pow_two];ac_rfl,
      Nat.mul_left_comm (n+1) 2, ←h,show 2+1=3 by rfl] at z
    omega

noncomputable def slack (n E : Nat) := n^3-6*bottom n E
noncomputable def area (n : Nat) := sum (slack n) (B n 2)

theorem slackEq {n E : Nat} (hn : 2≤n) (valid : E≤B n 2) :
    slack n E+6*bottom n E=n^3 := by
  have := rowCap (minSpec hn valid).1
  have := cap3 n
  unfold slack;omega

theorem slackMono {n E e : Nat} (hn : 2≤n) (valid : E≤B n 2) (le : e≤E) :
    slack n E≤slack n e :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left 6 (minMono hn valid le)) _

theorem slackScale {n E t : Nat} (hn : 2≤n) (valid : E≤B n 2) (ht : 1≤t) :
    t^3*slack n E ≤ slack (t*n) (t^2*E) ∧
    slack (t*n) (t^2*E) ≤ t^3*slack n E + t^3*(18*n) := by
  have nt : 2≤t*n := Nat.le_trans hn (by simpa using Nat.mul_le_mul_right n ht)
  have cap := Nat.le_trans (Nat.mul_le_mul_left (t^2) valid) (multiplyGrid ht).1
  have z := slackEq nt cap
  rw [Nat.mul_pow] at z
  have g := congrArg (fun x => t^3*x) (slackEq hn valid)
  dsimp only at g
  rw [Nat.mul_add,Nat.mul_left_comm (t^3) 6] at g
  have p := minScale hn valid ht
  rw [Nat.mul_left_comm (t^3) 3] at p
  rw [Nat.mul_left_comm (t^3) 18]
  omega

theorem lastSlack {n : Nat} (hn : 2≤n) : slack n (B n 2) ≤ 3*n^2 := by
  obtain ⟨G,sz,e,q⟩ := (minSpec hn (E:=B n 2) (by omega)).1
  have g := positive G.rel G.w 0
  have len : G.w.length=n := sz
  rw [e,q,len] at g
  unfold energy at g
  have h := Int.ofNat_inj.mpr (tri n)
  rw [Int.ofNat_add,Int.ofNat_mul,Int.ofNat_mul,show ((2:Nat):Int)=2 by rfl] at h
  have a : (n:Int)*(n:Int)*(n:Int)-6*bottom n (B n 2)≤3*(n:Int)*n := by
    have eq := congrArg (fun x => 3*(n:Int)*x) h
    dsimp only at eq
    rw [Int.mul_add,show 3*(n:Int)*(2*B n 2)=2*(3*(n:Int)*B n 2) by ac_rfl,
      show 3*(n:Int)*((n:Int)*n)=3*((n:Int)*n*n) by ac_rfl] at eq
    simp only [Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.add_zero] at g
    omega
  rw [←Int.ofNat_mul,←Int.ofNat_mul,show 3*(n:Int)*n=3*((n*n:Nat):Int) by rw [Int.ofNat_mul];ac_rfl] at a
  unfold slack
  rw [Nat.pow_succ,Nat.pow_two]
  omega

end GP.Tri
