import Minimum
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem uniqueBlock {a b r s : Nat} (hr : r<a) (hs : s<b)
    (e : B a 2+r=B b 2+s) : a=b ∧ r=s := by
  have ab : a≤b := by
    apply Nat.le_of_not_gt;intro h
    have := mono (show b+1≤a by omega) 2
    rw [pas2] at this;omega
  have ba : b≤a := by
    apply Nat.le_of_not_gt;intro h
    have := mono (show a+1≤b by omega) 2
    rw [pas2] at this;omega
  have t : a=b := by omega
  subst b; omega

noncomputable def roof (E : Nat) :=
  let a := Classical.choose (splitEdges E)
  B a 3+B (E-B a 2) 2

theorem roofAt {a r : Nat} (l : r<a) : roof (B a 2+r)=B a 3+B r 2 := by
  obtain ⟨s,h,g⟩ := Classical.choose_spec (splitEdges (B a 2+r))
  have e := (uniqueBlock l h g).1
  unfold roof
  dsimp only
  rw [←e,Nat.add_sub_cancel_left]

theorem roofG {n a r : Nat} (hn : 2≤n) (ha : r<a) (ok : B a 2+r≤B n 2) :
    Row n (B a 2+r) 3 (B a 3+B r 2) := by
  let p := profile a r 0
  have up : a≤n := by
    apply Nat.le_of_not_gt;intro h
    have z := mono (show n+1≤a by omega) 2
    rw [pas2] at z
    omega
  have fullPart (i k : Nat) (le : i≤a) : c (edges p) (desc i) k=B i k := by
    apply GP.Rows.complete
    intro j hj
    simp [p,profile,show j<a by omega,show j≤a by omega]
  have z (k : Nat) (kp : 0<k) : c (edges p) (desc n) (k+1)=B a (k+1)+B r k := by
    by_cases small : n=a
    · subst n
      have r0 : r=0 := by omega
      rw [fullPart _ _ (by omega),r0,GP.Rows.small kp];omega
    by_cases next : n=a+1
    · subst n
      rw [addNext,show p a=r by simp [p,profile],Nat.min_eq_right (by omega),
        fullPart a _ (by omega), fullPart r _ (by omega)]
    have g := witnessCount (a:=a) (b:=r) (z:=0) (n:=n) (by omega) (by omega) (by omega) k kp
    rw [GP.Rows.small kp,Nat.add_zero] at g;exact g
  refine ⟨⟨edges p,desc n⟩,descLen _,?_,z 2 (by decide)⟩
  have e := z 1 (by decide)
  rw [b1] at e;exact e

theorem roofSpec {n E : Nat} (hn : 2≤n) (le : E≤B n 2) :
    Row n E 3 (roof E) ∧ ∀ q, Row n E 3 q → q≤roof E := by
  obtain ⟨a,r,lt,rfl⟩ := splitEdges E
  rw [roofAt lt]
  exact ⟨roofG hn lt le, fun _ h => upperRow (k:=1) lt rfl h⟩

theorem roofSum (n : Nat) : sum roof (B n 2)=4*B (n+1) 5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pas2,sumSpan,ih]
    have block (x : Nat) (le : x≤n) :
        sum (fun i => roof (B n 2+i)) x = x*B n 3+B x 3 := by
      induction x with
      | zero => simp [sum,zeroB]
      | succ x h =>
        rw [sum,h (by omega),roofAt le,Nat.succ_mul,pascal x 2,show 2+1=3 by rfl]
        omega
    rw [block _ (by omega),pascal (n+1) 4,Nat.mul_add,←Nat.succ_mul,←point n 3]

end GP.Tri
