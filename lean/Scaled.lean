import Cubes
import LowerB
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


/-- Integer formulation of a lower-curve witness. The total size is k*n,
    so a part a represents a/k vertices. The extra unit permits rational
    approximations from the side of larger edge counts. -/
def Fractional (n E q A : Nat) :=
  ∃ (k : Nat) (u : Word), 0<k ∧ total id u=k*n ∧ Sorted u ∧
    (∀ a∈u, a≤k*A) ∧ k*k*E ≤ elem u 2 ∧ elem u 2 ≤ k*k*(E+1) ∧
    elem u 3+k*k*k*(3*(n*n)) ≤ k*k*k*(q+1)

theorem roundEdges {n k E : Nat} {u v : Word} (hk : 0<k) (sz : total id u=k*n)
    (size : total id v=n) (round : Rounded k 0 u v 0) (e : elem u 2 ≤ k*k*(E+1)) :
    elem v 2 ≤ E+n+1 := by
  have p := squares u
  have q := congrArg (fun z => k*k*z) (squares v)
  dsimp only at q
  have d := roundSq round hk
  rw [sz,show k*n*(k*n)=k*k*(n*n) by ac_rfl] at p
  rw [size,Nat.mul_add,show k*k*(2*elem v 2)=2*(k*k*elem v 2) by ac_rfl] at q
  rw [sz,show 2*k*(k*n)=2*(k*k*n) by ac_rfl] at d
  rw [Nat.mul_add,Nat.mul_one] at e
  apply cancelPos (Nat.mul_pos hk hk)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

theorem cubeBalance {n k A : Nat} {u v : Word}
    (hk : 0<k) (sz : total id u=k*n) (size : total id v=n)
    (sort : Sorted u) (bd : ∀ a∈u, a≤k*A) (round : Rounded k 0 u v 0) :
    k*k*k*elem v 3 + k*n*elem u 2 ≤ elem u 3 + k*k*k*(n*elem v 2) + k*k*k*n := by
  have p := newton u
  have q := congrArg (fun z => k*k*k*z) (newton v)
  dsimp only at q
  have d := roundCube round hk sort _ bd
  rw [sz,show k*n*(k*n)*(k*n)=k*k*k*(n*n*n) by ac_rfl] at p
  rw [size,Nat.mul_add,Nat.mul_add (k*k*k) (3*(n*elem v 2)),
    show k*k*k*(3*elem v 3)=3*(k*k*k*elem v 3) by ac_rfl,
    show k*k*k*(3*(n*elem v 2))=3*(k*k*k*(n*elem v 2)) by ac_rfl] at q
  rw [sz,size,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,show k*n+2*(k*n)=3*(k*n) by omega,
    show 3*(k*n)*(k*k)=3*(k*k*k*n) by ac_rfl] at d
  omega

theorem roundedWitness {n E q A : Nat} (hn : 1 ≤ n) (h : Fractional n E q A) :
    ∃ v : Word, total id v=n ∧ (∀ b∈v, b≤A) ∧ elem v 2 ≤ E+n+1 ∧
    elem v 3+n*E+3*(n*n) ≤ q+n*elem v 2+2*n := by
  obtain ⟨k,u,hk,sz,sort,bd,el,eu,ct⟩ := h
  obtain ⟨v,size,round⟩ := roundExact k n hk u sz
  refine ⟨v,size,roundMax round hk bd,roundEdges hk sz size round eu,?_⟩
  have step := cubeBalance hk sz size sort bd round
  have le := Nat.mul_le_mul_left (k*n) el
  rw [show k*n*(k*k*E)=k*k*k*(n*E) by ac_rfl] at le
  have big := Nat.mul_le_mul_left (k*k*k) hn
  rw [Nat.mul_one] at big
  rw [Nat.mul_add (k*k*k) q,Nat.mul_one] at ct
  apply cancelPos (Nat.mul_pos (Nat.mul_pos hk hk) hk)
  rw [Nat.mul_add,Nat.mul_add (k*k*k) (elem v 3),Nat.mul_add (k*k*k) (q+n*elem v 2),
    Nat.mul_add (k*k*k) q,show k*k*k*(2*n)=2*(k*k*k*n) by ac_rfl]
  omega

end GP.Digits
