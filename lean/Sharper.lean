import Comparison
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


def narrowEnd (n p E : Nat) :=
    (p+2)*(2*E) ≤ (p+1)*(n*n) ∧ ¬Layout.NearZero n (p+1) E

theorem fewEnd {n p : Nat} (hp : p ≤ 1) :
    sum (fun E => flag (narrowEnd n p E)) (B n 2+1) ≤ 10*n+1 := by
  apply narrow
  intro a b _ _ ha hb
  unfold narrowEnd Layout.NearZero at ha hb
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> omega

theorem lowerSweep {n p E : Nat} (hp : p≤1) (big : cutoff34≤n)
    (low : Layout.NearZero n (p+1) E) :
    ∃ h, Covers (Row n E (p+3)) 0 h ∧
       ∀ q, Row n E (p+3) q → q ≤ h+C34*n^(p+1)*(root n (p+2))^(p+1) := by
  have hn := Nat.le_trans (by decide : 1000≤cutoff34) big
  have sq := Nat.mul_le_mul_right n hn
  have := tri n
  have e : E+20*n≤B n 2 := by
    unfold Layout.NearZero at low
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> omega
  have le : (p+1+1)*(2*E) ≤ (p+1)*(n*n) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) low
  obtain ⟨l,h,cov,_,z,up⟩ := sweep hp big e (.zero le)
  rw [z low] at cov
  exact ⟨h,cov,up⟩

theorem strongerLow {p : Nat} (hp : p≤1) :
    AtMost (fun n => lowerH n p) (fun n => n^(p+3)*(root n (p+2))^(p+1)) := by
  let C := 2*enlarge p C34
  refine ⟨C34+11*C,cutoff34,?_⟩
  intro n big
  let M := (root n (p+2))^(p+1)
  let bound := C34*n^(p+1)*M
  let f := fun E => if (p+2)*(2*E) ≤ (p+1)*(n*n) then holes n (p+3) E else 0
  have row (E : Nat) : f E ≤ bound+flag (narrowEnd n p E)*(C*n^(p+2)) := by
    unfold f
    split
    · next under =>
      by_cases reg : Layout.NearZero n (p+1) E
      · obtain ⟨h,cov,up⟩ := lowerSweep hp big reg
        have win : Window n (p+3) E 0 bound :=
          ⟨0,h,cov,fun q hq => ⟨Nat.zero_le _,up q hq⟩⟩
        have := windowBound win
        omega
      · rw [yes (show narrowEnd n p E from ⟨under,reg⟩),Nat.one_mul,← lowerZone under]
        exact Nat.le_trans (coarse hp big) (Nat.le_add_left _ _)
    · omega
  have all (m : Nat) : sum f m ≤ m*bound+sum (fun E => flag (narrowEnd n p E)) m*(C*n^(p+2)) := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [sum,sum,Nat.succ_mul,Nat.add_mul]
      have := row m
      omega
  have hn : 1≤n := Nat.le_trans (by decide : 1≤cutoff34) big
  have sz : B n 2+1 ≤ n*n := by have := tri n;omega
  have ma : 1≤M := Nat.pow_pos (rootSpec n (p+2) hn (by omega)).1
  apply Nat.le_trans (all _)
  dsimp only
  rw [Nat.add_mul C34]
  apply Nat.add_le_add
  · apply Nat.le_trans (Nat.mul_le_mul_right _ sz)
    unfold bound M
    apply Nat.le_of_eq
    rw [Nat.pow_succ n (p+2),Nat.pow_succ n (p+1)]
    ac_rfl
  · have few := Nat.le_trans (fewEnd (n:=n) hp) (show 10*n+1≤11*n by omega)
    apply Nat.le_trans (Nat.mul_le_mul_right _ few)
    apply Nat.le_trans _ (Nat.mul_le_mul_left (11*C) (show n^(p+3)≤n^(p+3)*M by
      simpa using Nat.mul_le_mul_left (n^(p+3)) ma))
    apply Nat.le_of_eq
    rw [Nat.pow_succ n (p+2)]
    ac_rfl

theorem trianglesSevenHalves :
    AtMost (fun n => lowerH n 0) (fun n => n^3*root n 2) := by
  have a := strongerLow (p:=0) (by decide)
  simpa only [Nat.pow_one,show 0+1=1 by rfl] using a

end GP.Digits.Next
