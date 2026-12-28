import TTower
namespace GP.Digits.Tall
open GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


def mult (k : Nat) := (k+2)*(k+2)+2*(k+2)+aux k+30
def fence (k : Nat) := slots k+expense k+(mult k+expense k)*loss k+1
def threshold (k : Nat) := fence k^(2*(k+1))+1

theorem measureAll {k n : Nat} (pk : 1≤k) (big : threshold k≤n) :
    ∃ W, Size n k W := by
  let m := 2*(k+1)
  have mp : 1≤m := by unfold m;omega
  have hn : 1≤n := by unfold threshold at big;omega
  let r := root n m
  let a := r-1
  let W := aux k*r
  have al : 1≤aux k := by unfold aux;omega
  have dp : 1≤depth k := by unfold depth;omega
  have rb := rootSpec n m hn mp
  have l : fence k<r := orderPower (k:=m) (Nat.lt_of_lt_of_le big rb.2.2)
  have ag : fence k≤a := by unfold a;omega
  have gr : a^m<n := rb.2.1
  have pa : 1≤a := by unfold fence at ag;omega
  have pr : a≤W := by
    have := Nat.mul_le_mul_right r al
    unfold W a
    omega
  have hi : W≤(aux k*2)*a := by
    unfold W
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold a;omega)
  have up : tall k W≤loss k*a^(depth k) := by
    unfold loss;rw [←Nat.mul_pow];exact Nat.pow_le_pow_left hi _
  have comb : (mult k+expense k)*tall k W≤n := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ up)
    rw [←Nat.mul_assoc]
    have x : (mult k+expense k)*loss k≤a^2 := by
      have g := Nat.pow_le_pow_right pa (by decide : 1≤2)
      rw [Nat.pow_one] at g
      unfold fence at ag
      omega
    apply Nat.le_trans (Nat.mul_le_mul_right _ x)
    rw [←Nat.pow_add,show 2+depth k=m by unfold depth m;omega]
    exact Nat.le_of_lt gr
  have lg : slots k+1≤W := by unfold fence at ag;omega
  have tp := topPos lg
  rw [Nat.add_mul] at comb
  have small : mult k*tall k W≤n := by omega
  refine ⟨W,pk,lg,?_,?_,by omega,?_,?_⟩
  · have g := Nat.pow_le_pow_right (show 1≤W by omega) dp
    rw [Nat.pow_one] at g
    unfold tall
    unfold fence at ag
    omega
  · have b := Nat.mul_le_mul_left (aux k+30) tp
    rw [Nat.mul_one] at b
    unfold mult at small
    rw [show (k+2)*(k+2)+2*(k+2)+aux k+30=(k+2)*(k+2)+2*(k+2)+(aux k+30) by omega,
      Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 2] at small
    unfold bar;omega
  · unfold tall W
    rw [←Nat.pow_mul,Nat.mul_pow,show depth k*(k+1)=m*k by unfold depth m;ac_rfl,Nat.pow_mul r]
    have c := Nat.pow_le_pow_right al (show 1≤m*k from Nat.mul_pos mp pk)
    rw [Nat.pow_one] at c
    exact Nat.mul_le_mul c (Nat.pow_le_pow_left rb.2.2 k)
  apply Nat.le_trans up
  apply Nat.mul_le_mul_left
  apply orderRoot (k:=k+1) (by omega)
  rw [←Nat.pow_mul,←Nat.pow_mul,show depth k*(k+1)=m*k by unfold depth m;ac_rfl,
    Nat.mul_comm k (k+1),Nat.pow_mul a m,Nat.pow_mul (root n _)]
  exact Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_lt gr) (rootSpec n (k+1) hn (by omega)).2.2) _
end GP.Digits.Tall
