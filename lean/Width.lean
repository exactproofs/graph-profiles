import Scaled
import Rate
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


/-- Integer comparison with (2E)^(3/2)/6. -/
def BelowUpper (n E q : Nat) :=
  (6*(q+3*(n*n)))*(6*(q+3*(n*n))) ≤ (2*E)*(2*E)*(2*E)

/-- The elementary Goodman lower comparison at the test point. -/
def AboveGoodman (n E q : Nat) :=
  6*(n*q)+(2*E)*(n*n) ≥ 18*(n*n*n)+2*((2*E)*(2*E))

theorem densityWidth (n E q : Nat) (hn : 1 ≤ n) (he : E ≤ B n 2)
    (gt : AboveGoodman n E q) (up : BelowUpper n E q) :
    96 ≤ n ∧ 24*n ≤ 2*E ∧ 2*E+24*n ≤ n*n := by
  let X := 2*E
  let Y := 6*(q+3*(n*n))
  have u : Y*Y ≤ X*X*X := up
  have pos := Nat.mul_pos hn hn
  have xp : 0<X := by
    by_cases h : X=0
    · rw [h] at u
      have yp : 0<Y := by unfold Y;omega
      have := Nat.mul_pos yp yp
      omega
    omega
  have am := squareAM (n*X) Y
  rw [show 2*(n*X*Y)=X*(2*(n*Y)) by ac_rfl,
      show n*X*(n*X)=X*(X*(n*n)) by ac_rfl] at am
  have low : 2*(n*Y) ≤ X*(n*n)+X*X := by
    apply cancelPos xp
    rw [Nat.mul_add,show X*(X*X)=X*X*X by ac_rfl]
    omega
  change 18*(n*n*n)+2*(X*X) ≤ 6*(n*q)+X*(n*n) at gt
  have form : n*Y=6*(n*q)+18*(n*n*n) := by
    unfold Y
    rw [Nat.mul_left_comm n 6,Nat.mul_add n,Nat.mul_add,
      show n*(3*(n*n))=3*(n*n*n) by ac_rfl]
    omega
  have cost : 24*(n*n*n)+X*X ≤ X*(n*n) := by omega
  have ub : X ≤ n*n := by have := tri n;unfold X;omega
  have h := Nat.mul_le_mul_right (n*n-X) ub
  have eq : X*(n*n-X)+X*X=X*(n*n) := by rw [← Nat.mul_add,Nat.sub_add_cancel ub]
  have cmp := squareAM (2*X) (n*n)
  rw [show 2*(2*X*(n*n))=2*2*(X*(n*n)) by ac_rfl,
      show 2*X*(2*X)=2*2*(X*X) by ac_rfl] at cmp
  change 96 ≤ n ∧ 24*n ≤ X ∧ X+24*n ≤ n*n
  refine ⟨?_,?_,?_⟩
  · apply cancelPos (Nat.mul_pos pos hn)
    rw [Nat.mul_comm _ 96,show n*n*n*n=(n*n)*(n*n) by ac_rfl]
    omega
  · apply cancelPos pos
    rw [Nat.mul_left_comm (n*n) 24,Nat.mul_comm (n*n) X]
    omega
  · have t : 24*n ≤ n*n-X := by
      apply cancelPos pos
      rw [Nat.mul_left_comm (n*n) 24]
      omega
    omega

theorem sizeFacts {n m t : Nat} (hn : 96 ≤ n) (_nm : n=m+4) (rootT : Root n 2 t) :
    1 ≤ t ∧ 8*t ≤ n ∧ n ≤ t*t ∧ 4*(t*t) ≤ 5*n ∧ 8*B t 2 ≤ 5*n := by
  obtain ⟨ht,h,h'⟩ := rootT
  rw [Nat.pow_two] at h h'
  have large : 10 ≤ t := by
    apply Classical.byContradiction
    intro hh
    have := Nat.mul_le_mul (show t ≤ 9 by omega) (show t ≤ 9 by omega)
    omega
  have tmp := Nat.mul_le_mul_right t large
  have eq : (t-1)*(t-1)+2*t=t*t+1 := by
    cases t with
    | zero => omega
    | succ x => simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ];omega
  have := tri t
  omega

theorem binThree (a : Nat) : 6*B a 3+3*(a*a)=a*a*a+2*a := by
  induction a with
  | zero => decide
  | succ a ih =>
    have := tri a
    rw [pascal a 2,show 2+1=3 by rfl]
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.add_mul]
    omega

theorem cliqueEnd {n m t E q : Nat} (nm : n=m+4)
    (lo : 24*n ≤ 2*E) (hi : 2*E+24*n ≤ n*n)
    (st : 4*(t*t) ≤ 5*n) (up : BelowUpper n E q) :
    ∃ a : Nat, a ≤ m ∧ 2*t ≤ a ∧ B a 2 ≤ E ∧ q+m*m ≤ B a 3 := by
  obtain ⟨a,hs,hh⟩ := sqrtExists (2*E)
  have ss : n*n=m*m+8*m+16 := by rw [nm,squared]; omega
  have small : a ≤ m := orderRoot (k:=2) (by decide)
    (by rw [Nat.pow_two,Nat.pow_two];omega)
  have large : 2*t ≤ a := by
    apply Classical.byContradiction
    intro h
    have s := Nat.mul_le_mul (show a+1 ≤ 2*t by omega) (show a+1 ≤ 2*t by omega)
    rw [show 2*t*(2*t)=2*2*(t*t) by ac_rfl] at s
    omega
  have h' := Nat.le_of_lt hh
  have cube := Nat.mul_le_mul (Nat.mul_le_mul h' h') h'
  unfold BelowUpper at up
  rw [show (a+1)*(a+1)*((a+1)*(a+1))*((a+1)*(a+1)) =
      ((a+1)*(a+1)*(a+1))*((a+1)*(a+1)*(a+1)) by ac_rfl] at cube
  have lim : 6*(q+3*(n*n)) ≤ (a+1)*(a+1)*(a+1) :=
    orderRoot (k:=2) (by decide) (by rw [Nat.pow_two,Nat.pow_two];exact Nat.le_trans up cube)
  have ex : (a+1)*(a+1)*(a+1)=a*a*a+3*(a*a)+3*a+1 := by
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.add_mul];omega
  have aa := Nat.mul_le_mul small small
  have b := binThree a
  have := tri a
  exact ⟨a,small,large,by omega,by omega⟩


/-- The nonempty triangle interval in integer units. For dense rows,
    a rational approximation to the lower curve is enough. -/
theorem triangleB (n E q : Nat) (hn : 1 ≤ n) (he : E ≤ B n 2)
    (gt : AboveGoodman n E q) (up : BelowUpper n E q)
    (frac : (n-4)*(n-4)<4*E → Fractional n E q (2*n/3+1)) :
    Row n E 3 q := by
  obtain ⟨large,lo,hi⟩ := densityWidth n E q hn he gt up
  let m := n-4
  let t := root n 2
  let g := E-(3*t+1)
  have nm : n=m+4 := by unfold m;omega
  obtain ⟨pos,ts,width,st,d⟩ := sizeFacts (t:=t) large nm (rootSpec n 2 hn (by decide))
  have sm : 2*t ≤ m := by omega
  have eg : g+(3*t+1)=E := by unfold g;omega
  have ss : n*n=m*m+8*m+16 := by rw [nm,squared]; omega
  have em := tri m
  have sp := getSpace (g:=g) sm pos (by omega) (by omega)
  obtain ⟨a,ma,ta,ea,qa⟩ := cliqueEnd nm lo hi st up
  obtain ⟨T,okT,et,bt⟩ := upperEnd sm pos sp ma ta (by omega) (by omega)
  have low : ∃ S : Relation, Allowed S (desc t) (segment t t) ∧ c S (labels m t) 2=g ∧
        baseline3 S (labels m t) (segment t t) ≤ q := by
    by_cases small : 4*E≤m*m
    · obtain ⟨S,ok,es,bs⟩ := sparseEnd sm pos sp (by omega)
      exact ⟨S,ok,es,by omega⟩
    · obtain ⟨u,sz,bound,ed,cc⟩ := roundedWitness hn (frac (by change m*m<4*E;omega))
      exact lowerEnd sm pos sp nm large d (by omega) u sz bound (by omega) (by omega) ed cc
  obtain ⟨S,okS,es,bs⟩ := low
  have len := (ordered sm).length_eq.trans (descLen m)
  have cover := connect (layout sm pos) (by omega) okS okT (es.trans et.symm)
  rw [len,← nm,et,eg] at cover
  exact cover q bs (by omega)

end GP.Digits
