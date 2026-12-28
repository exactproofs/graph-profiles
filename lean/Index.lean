import Comparison
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem intTangent (a x : Nat) :
    (2*a+1)*x ≤ x*x+a*(a+1) := by
  by_cases le : a≤x
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
    have m : z≤z*z := by
      cases z with
      | zero => omega
      | succ z => rw [Nat.succ_mul];omega
    rw [squared,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.mul_succ,
       Nat.mul_assoc,Nat.mul_assoc]
    omega
  · obtain ⟨z,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
    subst a
    rw [Nat.mul_succ,squared,Nat.add_mul,Nat.mul_assoc,Nat.add_mul x z x,Nat.mul_comm z x]
    omega

theorem intSharp {x a : Nat} (lo : a≤x) (hi : x≤a+1) :
    (2*a+1)*x = x*x+a*(a+1) := by
  rcases (show x=a ∨ x=a+1 by omega) with rfl|rfl <;>
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.add_mul,Nat.zero_mul] <;> omega

theorem totalTangent (a : Nat) (u : Word) :
    (2*a+1)*total id u ≤ sq u + u.length*(a*(a+1)) := by
  induction u with
  | nil => simp [total,sq]
  | cons x u ih =>
    change (2*a+1)*(total id u+x) ≤ sq u+x*x+(u.length+1)*(a*(a+1))
    rw [Nat.mul_add,Nat.succ_mul u.length]
    have := intTangent a x
    omega

theorem totalSharp (a : Nat) (u : Word) (flat : ∀ x∈u, a≤x ∧ x≤a+1) :
    (2*a+1)*total id u = sq u + u.length*(a*(a+1)) := by
  induction u with
  | nil => simp [total,sq]
  | cons x u ih =>
    have prev := ih (fun y hy => flat y (by simp [hy]))
    obtain ⟨lo,hi⟩ := flat x (by simp)
    change (2*a+1)*(total id u+x) = sq u+x*x+(u.length+1)*(a*(a+1))
    rw [Nat.mul_add,Nat.succ_mul u.length]
    have := intSharp lo hi
    omega

theorem unitLoss {a b h r : Nat} (lt : h<b) (reserve : b+r ≤ a) :
    b*b + (2*a+1)*h+2*r < h*h+(2*a+1)*b := by
  obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have hz : 1≤z := by omega
  have cmp := Nat.mul_le_mul_right z reserve
  have g := Nat.mul_le_mul_left r hz
  rw [Nat.mul_one] at g
  rw [e,Nat.add_mul,Nat.add_mul] at cmp
  rw [e,squared,Nat.mul_add (2*a+1) h z,Nat.add_mul (2*a) 1 z,Nat.mul_assoc]
  omega

/-- No earlier last part meets the edge threshold, even if the other
parts in the competitor are unbalanced or zero. -/
theorem firstThreshold {n i E a b r h : Nat} {u : Word} (pt : Point n i E a b u r)
    (lt : h<b) (v : Word) (len : v.length=i+1) (sz : total id v+h=n) :
    elem (h::v) 2 < E := by
  let w := a::u
  have near : ∀ x∈w, a≤x ∧ x≤a+1 := by
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · omega
    · exact pt.stage.bal x e
  have size : total id w+b=n := by
    change total id u+a+b=n
    have := pt.stage.sz
    omega
  have l : w.length=i+1 := by simp [w,pt.stage.len]
  have sharp := totalSharp a w near
  have bound := totalTangent a v
  rw [l] at sharp
  rw [len] at bound
  have delta := unitLoss lt pt.reserve
  have rel := congrArg (fun t => (2*a+1)*t) (sz.trans size.symm)
  dsimp only at rel
  rw [Nat.mul_add,Nat.mul_add] at rel
  have va := squares (h::v)
  change 2*elem (h::v) 2+(sq v+h*h)=(total id v+h)*(total id v+h) at va
  rw [sz] at va
  have wa := squares (b::w)
  change 2*elem (b::w) 2+(sq w+b*b)=(total id w+b)*(total id w+b) at wa
  have eq : elem (b::w) 2=E+r :=
    (elemPerm (List.Perm.swap _ _ _) 2).trans pt.edges
  rw [size,eq] at wa
  omega

theorem strictlyAboveTuran {n i E a b r : Nat} {u : Word}
    (pt : Point n i E a b u r) (last : 1≤b)
    (v : Word) (len : v.length=i+1) (sz : total id v=n) : elem v 2 < E := by
  have low := firstThreshold (h:=0) pt last v len sz
  rw [elemStep,Nat.zero_mul,Nat.add_zero,show 1+1=2 by rfl] at low
  exact low

/-- The comparison with a balanced vector is over all vectors of that
length with the same sum, independent of any graph extremum theorem. -/
theorem balancedMax {u v : Word} (flat : Flat u) (len : v.length=u.length)
    (sz : total id v=total id u) : elem v 2 ≤ elem u 2 := by
  obtain ⟨a,h⟩ := flat
  have t := totalSharp a u h
  have b := totalTangent a v
  have v2 := squares v
  have u2 := squares u
  rw [sz,len] at b
  rw [sz] at v2
  omega

theorem upperTuran {n i E a b r : Nat} {u : Word} (pt : Point n i E a b u r) :
    ∃ v, v.length=i+2 ∧ total id v=n ∧ Flat v ∧ E ≤ elem v 2 := by
  obtain ⟨x,q,s⟩ := initialStage n (i+1)
  have size : total id (x::q)=n := by
    change total id q+x=n
    have := s.sz
    omega
  have len : (x::q).length=i+2 := by rw [List.length_cons,s.len]
  have flat : Flat (x::q) := by
    refine ⟨x,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with e|e
    · omega
    · exact s.bal y e
  have max := balancedMax (v:=a::b::u) flat (by simp [pt.stage.len,len]) (pt.stage.mass.trans size.symm)
  have e := pt.edges
  unfold level at e
  exact ⟨_,len,size,flat,by omega⟩

theorem enoughVertices {n i E a b r : Nat} {u : Word}
    (pt : Point n i E a b u r) (last : 1≤b) : i+2 ≤ n := by
  have h := atLeast 1 u (fun x hx =>
    Nat.le_trans last (Nat.le_trans pt.stage.last (pt.stage.bal x hx).1))
  rw [pt.stage.len,Nat.mul_one] at h
  have := pt.stage.sz
  have := pt.stage.last
  omega

end GP.Digits.Next
