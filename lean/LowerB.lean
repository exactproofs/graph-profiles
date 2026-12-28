import Delete
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


/-- Cost accounting in natural numbers, with a signed initial edge error
    represented by moving the two edge terms to opposite sides. -/
theorem charge (n m E q e0 e4 g d t0 t4 D : Nat) (nm : n=m+4) (hn : 96 ≤ n)
    (ed : e0 ≤ E+n+1) (low : t0+n*E+3*(n*n) ≤ q+n*e0+2*n)
    (cost : 16*(t4+m*e0) ≤ 16*(t0+m*e4)+4*(9*(n*n)))
    (del : d ≤ D) (size : 8*D ≤ 5*n) (thin : e4 ≤ E)
    (ge : g ≤ E) : t4+(g-(e4-d))*m+D ≤ q := by
  have hh : g-(e4-d)+e4 ≤ E+D := by omega
  have m1 := Nat.mul_le_mul_right m hh
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_comm e4 m,Nat.mul_comm E m] at m1
  have m2 := Nat.mul_le_mul size (show m ≤ n by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc] at m2
  have m3 := Nat.mul_le_mul_right n hn
  have e : n*E=m*E+4*E := by rw [nm,Nat.add_mul]
  have e' : n*e0=m*e0+4*e0 := by rw [nm,Nat.add_mul]
  omega

theorem lowerEnd {m t g n E q A : Nat} (sm : 2*t ≤ m) (pos : 1 ≤ t)
    (sp : Space (labels m t) (desc t) (segment t t) g)
    (nm : n=m+4) (hn : 96 ≤ n) (size : 8*B t 2 ≤ 5*n) (ge : g ≤ E)
    (u : Word) (sz : total id u=n) (bound : ∀ a∈u, a ≤ A)
    (ab : A+2*t ≤ m) (sur : n+1 ≤ 4*(m-A))
    (ed : elem u 2 ≤ E+n+1)
    (low : elem u 3+n*E+3*(n*n) ≤ q+n*elem u 2+2*n) :
    ∃ T : Relation, Allowed T (desc t) (segment t t) ∧ c T (labels m t) 2=g ∧
        baseline3 T (labels m t) (segment t t) ≤ q := by
  obtain ⟨v,sv,bv,hv,price⟩ := prune 4 m n A u (by omega) (by omega) bound
  obtain ⟨R,j,er,tr⟩ := roundedCore m t v sv sm (fun x hx => by have := bv x hx;omega)
  have lab := layout sm pos
  obtain ⟨S,ok,eq,down,_,_⟩ := clearPart lab j
  obtain ⟨T,okT,edge,up,_⟩ := adjust lab sp ok
  have d := cap R (desc t) 2
  have l := cap T (segment t t) 2
  rw [descLen] at d
  rw [segLen] at l
  have fee := charge n m E q (elem u 2) (elem v 2) g (c R (desc t) 2)
    (elem u 3) (elem v 3) (B t 2) nm hn ed low price d size (by omega) ge
  rw [show elem v 2-c R (desc t) 2=c S (labels m t) 2 by omega] at fee
  have len := (ordered sm).length_eq
  rw [descLen] at len
  rw [len] at up
  refine ⟨T,okT,edge,?_⟩
  unfold baseline3
  omega

theorem sparseEnd {m t g : Nat} (sm : 2*t ≤ m) (pos : 1 ≤ t)
    (sp : Space (labels m t) (desc t) (segment t t) g) (small : 4*g ≤ m*m) :
    ∃ T : Relation, Allowed T (desc t) (segment t t) ∧ c T (labels m t) 2=g ∧
        baseline3 T (labels m t) (segment t t) = 0 := by
  let x := m/2
  let y := m-x
  let X := List.replicate x 0
  let Y := List.replicate y 1
  let R := edges id
  have ix : Independent R X := by
    intro i hi j hj
    rw [(List.mem_replicate.mp hi).2,(List.mem_replicate.mp hj).2];rfl
  have iy : Independent R Y := by
    intro i hi j hj
    rw [(List.mem_replicate.mp hi).2,(List.mem_replicate.mp hj).2];rfl
  have adj : Joined R X Y := by
    intro i hi j hj
    rw [(List.mem_replicate.mp hi).2,(List.mem_replicate.mp hj).2];rfl
  have lab := layout sm pos
  have bal : g ≤ x*y := by
    have := RowBounds.Digits.balanced m
    unfold y x;omega
  have zero : c R (X++Y) 3=0 := by
    rw [linearCount ix adj 2,independentZero iy (by omega),independentZero iy (by omega),Nat.mul_zero]
  have num : c R (X++Y) 2=x*y := by
    rw [linearCount ix adj 1,independentZero iy (by omega),c1,Nat.zero_add]
    simp [X,Y]
  obtain ⟨S,join,counts,ind1,ind2⟩ := place sm R X Y
    (by simp [X,Y,x,y];omega) (by simp [X,x];omega) (by simp [Y,x,y];omega) adj
  have empty : c S (labels m t) 3=0 := (counts 3).trans zero
  have numS := (counts 2).trans num
  have zU : c S (desc t) 2 = 0 := independentZero (ind1 ix) (by decide)
  have zV : c S (segment t t) 2 = 0 := independentZero (ind2 iy) (by decide)
  obtain ⟨D,a,h⟩ := sp.lower
  obtain ⟨T,ok,eq,h3,_,ev⟩ := trim lab ⟨independentOfZero S _ zU,join⟩ a
    (c S (labels m t) 2-g) (by omega)
  refine ⟨T,ok,by omega,?_⟩
  unfold baseline3;omega

end GP.Digits
