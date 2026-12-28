import Checks34
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


/-- Finite minimum claim in the positive-part range. The last part b
is the smaller one. The other i+1 parts (a::u) are balanced, a is a
smallest such part and r counts deleted edges incident with it. -/
def NamedMinimum (n d : Nat) : Prop :=
  ∀ i E a b u r, Point n i E a b u r → 1 ≤ b → d ≤ i+2 →
    ∃ m, Row n E d m ∧ m+r*elem u (d-2)=elem (a::b::u) d ∧
        ∀ q, Row n E d q → m ≤ q

theorem pointIdentity {n i E a b r : Nat} {u : Word} (pt : Point n i E a b u r)
    (p : Nat) :
    elem (a::b::u) (p+3)-r*elem u (p+1)+r*elem u (p+1)=elem (a::b::u) (p+3) := by
  have ab : r≤a*b := by
    by_cases zero : b=0
    · rw [pt.zero zero];omega
    have := Nat.mul_le_mul_left a (show 1≤b by omega)
    rw [Nat.mul_one] at this
    have := pt.reserve
    omega
  have h := offset14 u a b (a*b-r) p r 0 (by omega)
  rw [Nat.zero_mul,Nat.add_zero] at h
  omega

theorem toNamed {n p : Nat} (ext : Canonical n (p+3)) :
    NamedMinimum n (p+3) := by
  intro i E a b u r pt positive _
  have g := pt.stage.last
  refine ⟨_,pointRow pt p,pointIdentity pt p,?_⟩
  intro q hq
  have le := ext _ _ _ _ _ _ pt (by omega) q hq
  rw [show p+3-2=p+1 by omega] at le
  omega

theorem firstMin {a : Nat} {u : Word} (pos : 0<u.length)
    (bal : ∀ x∈u, a≤x ∧ x≤a+1) :
    ∃ h v, u.Perm (h::v) ∧ a≤h ∧ ∀ x∈v, h≤x ∧ x≤h+1 := by
  by_cases ha : a∈u
  · have eq := List.perm_cons_erase ha
    exact ⟨a,u.erase a,eq,Nat.le_refl _,fun x hx =>
      bal x (eq.symm.subset (List.mem_cons_of_mem _ hx))⟩
  cases u with
  | nil => simp at pos
  | cons h v =>
    have hh := bal h (by simp)
    refine ⟨h,v,List.Perm.refl _,hh.1,fun x hx => ?_⟩
    have t := bal x (by simp [hx])
    have : x≠a := by intro e; apply ha; rw [← e];simp [hx]
    omega

/-- A zero last part can be eliminated, including a Turan knot. -/
theorem removeEmpty {n i E a r : Nat} {u : Word}
    (pt : Point n i E a 0 u r) (pos : 0<i) :
    ∃ h v, Point n (i-1) E h a v 0 ∧
       ∀ j, elem (a::0::u) j=elem (h::a::v) j := by
  have zero := pt.zero rfl
  have len := pt.stage.len
  obtain ⟨h,v,per,le,near⟩ := firstMin (by omega : 0<u.length) pt.stage.bal
  have vl := per.length_eq
  rw [List.length_cons] at vl
  have eq (j : Nat) : elem (a::0::u) j=elem (h::a::v) j := by
    have t : (a::0::u).Perm (0::h::a::v) :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ ((List.Perm.cons _ per).trans
         (List.Perm.swap _ _ _)))
    rw [elemPerm t]
    cases j with
    | zero => simp
    | succ j => rw [elemStep,Nat.zero_mul,Nat.add_zero]
  have tm := elemPerm per 1
  rw [first,first] at tm
  change total id u=total id v+h at tm
  have sz := pt.stage.sz
  refine ⟨h,v,⟨⟨by omega,by omega,le,near⟩,?_,by omega,by omega⟩,eq⟩
  have e := pt.edges
  unfold level at e ⊢
  rw [eq] at e
  omega

theorem fromNamed {n p : Nat} (exactMin : NamedMinimum n (p+3)) :
    Canonical n (p+3) := by
  intro i E a b u r pt pa q hq
  by_cases short : i+2 < p+3
  · rw [vanish _ _ (by simp [pt.stage.len];omega)]
    exact Nat.zero_le _
  by_cases last : b=0
  · subst b
    obtain ⟨h,v,point,eq⟩ := removeEmpty pt (by omega)
    rw [eq]
    by_cases small : i-1+2<p+3
    · rw [vanish _ _ (by simp [point.stage.len];omega)]
      exact Nat.zero_le _
    obtain ⟨t,_,e,cmp⟩ := exactMin _ _ _ _ _ _ point pa (by omega)
    rw [Nat.zero_mul,Nat.add_zero] at e
    have := cmp q hq
    omega
  obtain ⟨t,_,e,cmp⟩ := exactMin _ _ _ _ _ _ pt (by omega) (by omega)
  have := cmp q hq
  omega

theorem equivalent {n p : Nat} :
    Canonical n (p+3) ↔ NamedMinimum n (p+3) := ⟨toNamed,fromNamed⟩

theorem fullFromMinimum {p : Nat} (hp : p ≤ 1)
    (mine : ∃ N, ∀ n : Nat, N ≤ n → NamedMinimum n (p+3)) :
    AtMost (fun n => H n (p+3)) (smallRate p) := by
  obtain ⟨N,g⟩ := mine
  exact holes34 hp ⟨N,fun n h => fromNamed (g n h)⟩

end GP.Digits.Next
