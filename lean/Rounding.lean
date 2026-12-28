import Strips
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


abbrev sq (u : Word) := total (fun x => x*x) u

theorem first (u : Word) : elem u 1 = total id u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [elemStep,elemZero,Nat.mul_one,ih,total]; rfl

theorem squared (a b : Nat) : (a+b)*(a+b) = a*a + b*b + 2*(a*b) := by
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a];omega

theorem squares (u : Word) : 2*elem u 2 + sq u = total id u * total id u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [elemStep,first,Nat.mul_add]
    change 2*elem u 2+2*(a*total id u)+(sq u+a*a)=(total id u+a)*(total id u+a)
    rw [squared,Nat.mul_comm a (total id u)]
    omega

theorem squareAM (a b : Nat) : 2*(a*b) ≤ a*a+b*b := by
  have forward (x y : Nat) (h : x ≤ y) : 2*(x*y) ≤ x*x+y*y := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [squared,Nat.mul_add x x z];omega
  rcases Nat.le_total a b with h|h
  · exact forward a b h
  · rw [Nat.mul_comm a b,Nat.add_comm]
    exact forward b a h

theorem tangent (a : Nat) (u : Word) :
    2*(a*total id u) ≤ sq u + u.length*(a*a) := by
  induction u with
  | nil => simp [total,sq]
  | cons x u ih =>
    change 2*(a*(total id u+x)) ≤ sq u+x*x+(u.length+1)*(a*a)
    rw [Nat.mul_add,Nat.mul_add,Nat.succ_mul u.length]
    have := squareAM a x
    omega

theorem cauchy (u : Word) : total id u*total id u ≤ u.length*sq u := by
  induction u with
  | nil => exact Nat.le_refl 0
  | cons a u ih =>
    change (total id u+a)*(total id u+a) ≤ (u.length+1)*(sq u+a*a)
    rw [squared,Nat.mul_comm (total id u) a,Nat.succ_mul u.length,Nat.mul_add]
    have := tangent a u
    omega

theorem closeSquare (a x : Nat) (lo : a ≤ x+1) (hi : x ≤ a+1) :
    x*x+a*a ≤ 2*(a*x)+1 := by
  rcases (show x=a ∨ x=a+1 ∨ a=x+1 by omega) with h|h|h
  · rw [h]; omega
  · rw [h];simp only [Nat.succ_mul,Nat.mul_succ];omega
  · rw [h];simp only [Nat.succ_mul,Nat.mul_succ];omega

theorem nearTangent (a : Nat) (u : Word)
    (close : ∀ x ∈ u, a ≤ x+1 ∧ x ≤ a+1) :
    sq u + u.length*(a*a) ≤ 2*(a*total id u)+u.length := by
  induction u with
  | nil => simp [sq,total]
  | cons x u ih =>
    have prev := ih (fun y hy => close y (by simp [hy]))
    obtain ⟨hl,hh⟩ := close x (by simp)
    have h := closeSquare a x hl hh
    change sq u+x*x+(u.length+1)*(a*a) ≤ 2*(a*(total id u+x))+(u.length+1)
    rw [Nat.succ_mul,Nat.mul_add,Nat.mul_add]
    omega

theorem partsId {n E r e : Nat} {u : Word} (sz : r+total id u=n)
    (edges : elem u 2+elem u 1*r+e=E) :
    2*E + (sq u+r*r) = n*n+2*e := by
  rw [← edges,first,← sz,squared,Nat.mul_comm r (total id u),Nat.mul_add,Nat.mul_add]
  have := squares u
  omega

theorem leftComparison {n E r e : Nat} {u : Word} (sz : r+total id u=n)
    (edges : elem u 2+elem u 1*r+e=E) :
    (u.length+1)*(2*E) ≤ u.length*(n*n)+(u.length+1)*(2*e) := by
  have cmp := cauchy (r::u)
  change (total id u+r)*(total id u+r) ≤ (u.length+1)*(sq u+r*r) at cmp
  rw [Nat.add_comm] at sz
  rw [sz] at cmp
  rw [Nat.add_comm] at sz
  have h := congrArg (fun z => (u.length+1)*z) (partsId sz edges)
  dsimp only at h
  rw [Nat.mul_add,Nat.mul_add (u.length+1) (n*n),Nat.succ_mul u.length (n*n)] at h
  omega


theorem rightComparison {n E a b e : Nat} {u : Word}
    (sz : a+b+total id u=n)
    (edges : elem u 2+elem u 1*(a+b)+e=E)
    (cnt : u.length ≤ n)
    (close : ∀ x ∈ u, a ≤ x+1 ∧ x ≤ a+1)
    (round : e ≤ a*b+n) :
    (u.length+1)*(n*n)+(u.length+2)*(4*e) ≤
    (u.length+2)*(2*E)+(u.length+2)*((a+b)*(a+b))+(u.length+2)*(3*n) := by
  let k := u.length+2
  have cmp : sq u + 2*e + k*(a*a) ≤ 2*(a*n)+3*n := by
    have := nearTangent a u close
    rw [← sz,Nat.mul_add a (a+b),Nat.mul_add a a,sz]
    unfold k
    rw [Nat.add_mul u.length 2]
    omega
  have h := Nat.mul_le_mul_left k cmp
  rw [Nat.mul_add,Nat.mul_add k (sq u),Nat.mul_add k (2*(a*n)),
    show k*(k*(a*a))=(k*a)*(k*a) by ac_rfl,
    show k*(2*(a*n))=2*((k*a)*n) by ac_rfl] at h
  have sqb := squareAM (k*a) n
  have t := congrArg (fun z => k*z) (partsId sz edges)
  dsimp only at t
  rw [Nat.mul_add,Nat.mul_add k (sq u),Nat.mul_add k (n*n)] at t
  have eq : k*(n*n) = (u.length+1)*(n*n)+n*n := Nat.succ_mul _ _
  change (u.length+1)*(n*n)+k*(4*e) ≤ k*(2*E)+k*((a+b)*(a+b))+k*(3*n)
  rw [show k*(4*e)=2*(k*(2*e)) by
    change k*(2*2*e)=2*(k*(2*e))
    ac_rfl]
  omega

def widthK (L : Nat) := 64*(1+9*L+2)

/-- The integral knot test implies the capacities used by uniformInner.
    The large parts differ by at most one. Only the upper side of
    the rounding error for e is used. -/
theorem fromStrips {n E a b e U L : Nat} {u : Word}
    (hu : 1 ≤ U) (hn : n ≤ U*U*U)
    (sz : a+b+total id u=n)
    (edges : elem u 2+elem u 1*(a+b)+e=E)
    (cnt : u.length ≤ n) (index : u.length+1 ≤ U)
    (close : ∀ x ∈ u, a ≤ x+1 ∧ x ≤ a+1)
    (round : e ≤ a*b+n)
    (left : u.length*(n*n) ≤ (u.length+1)*(2*E))
    (right : (u.length+2)*(2*E) ≤ (u.length+1)*(n*n))
    (good : ¬removed n U (widthK L*U^4) E) :
    16*((1+9*L+2)*(U*U)*(U*U)) ≤ e ∧
    4*e+8*((1+9*L+2)*(U*U)*(U*U)) ≤ (a+b)*(a+b) := by
  let W := widthK L*U^4
  let D := (1+9*L+2)*(U*U)*(U*U)
  have we : W = 64*D := by
    unfold W D widthK
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  have nd : n ≤ D := by
    apply Nat.le_trans hn
    have h := Nat.mul_le_mul (show 1 ≤ 1+9*L+2 by omega) hu
    have h' := Nat.mul_le_mul_left (U*U*U) h
    rw [Nat.one_mul,Nat.mul_one] at h'
    apply Nat.le_trans h'
    unfold D
    apply Nat.le_of_eq
    ac_rfl
  have notBand (i : Nat) (hi : i ≤ U) : ¬strip n W i E :=
    fun h => good (Or.inr ⟨i,by omega,h⟩)
  have n1 := notBand u.length (by omega)
  have n2 := notBand (u.length+1) index
  unfold strip at n1 n2
  rw [show u.length+1+1=u.length+2 by omega] at n2
  have l := leftComparison sz edges
  have h := rightComparison sz edges cnt close round
  have low : W ≤ 2*e := by
    apply cancelPos (show 0<u.length+1 by omega)
    omega
  have gap : W+4*e ≤ (a+b)*(a+b)+3*n := by
    apply cancelPos (show 0<u.length+2 by omega)
    rw [Nat.mul_add,Nat.mul_add (u.length+2) ((a+b)*(a+b))]
    omega
  change 16*D ≤ e ∧ 4*e+8*D ≤ (a+b)*(a+b)
  omega

end GP.Digits
