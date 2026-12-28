import Bridge
import Delete
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- An integral stage of the canonical multipartite construction.
The first designated part is the smallest of the large parts. -/
structure Stage (n i a b : Nat) (u : Word) : Prop where
  len : u.length = i
  sz : a+b+total id u=n
  last : b≤a
  bal : ∀ x∈u, a≤x ∧ x≤a+1

def level (a b : Nat) (u : Word) := elem (a::b::u) 2

def Flat (v : Word) : Prop := ∃ a : Nat, ∀ x∈v, a ≤ x ∧ x ≤ a+1

theorem distribute (i a z : Nat) (hz : z≤i) :
    ∃ u : Word, u.length=i ∧ total id u=i*a+z ∧ ∀ x∈u, a≤x ∧ x≤a+1 := by
  induction i generalizing z with
  | zero =>
    have : z=0 := by omega
    exact ⟨[],by simp [total,this]⟩
  | succ i ih =>
    cases z with
    | zero =>
      obtain ⟨u,l,t,h⟩ := ih 0 (by omega)
      refine ⟨a::u,by simp [l],?_,?_⟩
      · change total id u+a=_
        rw [Nat.succ_mul];omega
      · intro x hx
        rcases List.mem_cons.mp hx with e|e
        · omega
        · exact h x e
    | succ z =>
      obtain ⟨u,l,t,h⟩ := ih z (by omega)
      refine ⟨(a+1)::u,by simp [l],?_,?_⟩
      · change total id u+(a+1)=_
        rw [Nat.succ_mul];omega
      · intro x hx
        rcases List.mem_cons.mp hx with e|e
        · omega
        · exact h x e

theorem initialStage (n i : Nat) : ∃ a u, Stage n i a 0 u := by
  let a := n/(i+1)
  let z := n%(i+1)
  have hz : z≤i := Nat.le_of_lt_succ (Nat.mod_lt n (by omega))
  obtain ⟨u,l,t,h⟩ := distribute i a z hz
  have b : z+(i+1)*a=n := Nat.mod_add_div n _
  rw [Nat.succ_mul] at b
  exact ⟨a,u,l,by omega,Nat.zero_le _,h⟩

theorem partCount (a b : Nat) (u : Word) :
    level a b u=elem u 2+elem u 1*(a+b)+a*b := by
  unfold level
  rw [elemStep,elemStep,elemStep,elemZero,Nat.mul_one,Nat.mul_add a,
    Nat.mul_add (elem u 1),Nat.mul_comm a (elem u 1),Nat.mul_comm b (elem u 1),show 1+1=2 by rfl]
  omega

variable {n i a b E : Nat} {u : Word}

theorem Stage.mass (s : Stage n i a b u) : total id (a::b::u)=n := by
  change GP.Rows.total id u+b+a = n
  have := s.sz
  omega

theorem Stage.advance (s : Stage n i a b u) :
    Flat (a::b::u) ∨ ∃ a' u', Stage n i a' (b+1) u' ∧
       level a' (b+1) u' + b = level a b u + a' := by
  have sz := s.sz
  have ba := s.last
  by_cases more : a+1 ∈ u
  · by_cases eq : b=a
    · left
      refine ⟨a,?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with h|h|h
      · omega
      · omega
      · exact s.bal x h
    let v := u.erase (a+1)
    have perm : u.Perm ((a+1)::v) := List.perm_cons_erase more
    have vl := perm.length_eq
    rw [List.length_cons,s.len] at vl
    have tv := elemPerm perm 1
    rw [first,first] at tv
    change total id u=total id v+(a+1) at tv
    right
    refine ⟨a,a::v,⟨by simp [vl],?_,by omega,?_⟩,?_⟩
    · change a+(b+1)+(total id v+a)=n
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with h|h
      · omega
      · exact s.bal x (perm.symm.subset (List.mem_cons_of_mem _ h))
    · have move : (a::b::u).Perm ((a+1)::b::a::v) := by
        exact (List.Perm.cons a (List.Perm.cons b perm)).trans
          ((List.Perm.cons a (List.Perm.swap _ _ _)).trans
            ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))))
      have v0 : level a b u=level (a+1) b (a::v) := elemPerm move 2
      rw [v0,partCount,partCount,Nat.succ_mul a b,Nat.mul_succ a b,
        show a+1+b=a+(b+1) by omega]
      omega
  · by_cases fin : a≤b+1
    · left
      refine ⟨b,?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with h|h|h
      · omega
      · omega
      · have := s.bal x h
        have hne : x≠a+1 := fun e => more (e ▸ h)
        omega
    right
    obtain ⟨y,hy⟩ : ∃ y, a=y+1 := ⟨a-1,by omega⟩
    refine ⟨y,u,⟨s.len,by omega,by omega,?_⟩,?_⟩
    · intro x hx
      have := s.bal x hx
      have hne : x≠a+1 := fun e => more (e ▸ hx)
      omega
    · rw [hy,partCount,partCount,Nat.succ_mul y b,Nat.mul_succ y b,
        show y+1+b=y+(b+1) by omega]
      omega


/-- The arithmetic data underlying the extremal formula.  If the last
part is empty the product is the Turan graph, without any deletion. -/
structure Point (n i E a b : Nat) (u : Word) (r : Nat) : Prop where
  stage : Stage n i a b u
  edges : level a b u = E+r
  reserve : b+r ≤ a
  zero : b=0 → r=0

theorem reachLevel (fuel : Nat) (s : Stage n i a b u)
    (start : level a b u ≤ E) (room : n≤fuel+b) :
    ∃ a' b' u' M r, Point n i M a' b' u' r ∧ M≤E ∧
        (M=E ∨ (Flat (a'::b'::u') ∧ r=0)) := by
  induction fuel generalizing a b u with
  | zero =>
    have sz := s.sz
    have := s.last
    have hu : total id u=0 := by omega
    have z : a=0 := by omega
    have h : Flat (a::b::u) := by
      refine ⟨0,fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with h|h|h
      · omega
      · omega
      · have := s.bal x h;omega
    exact ⟨a,b,u,_,0,⟨s,rfl,by omega,by omega⟩,start,Or.inr ⟨h,rfl⟩⟩
  | succ k ih =>
    by_cases exactHit : level a b u=E
    · exact ⟨a,b,u,E,0,⟨s,exactHit,s.last,by omega⟩,Nat.le_refl _,Or.inl rfl⟩
    rcases s.advance with stop|⟨a',v,t,step⟩
    · exact ⟨a,b,u,_,0,⟨s,rfl,s.last,by omega⟩,start,Or.inr ⟨stop,rfl⟩⟩
    by_cases h : level a' (b+1) v ≤ E
    · exact ih t h (by omega)
    have gap : b+1+(level a' (b+1) v-E) ≤ a' := by
      omega
    exact ⟨a',b+1,v,E,level a' (b+1) v-E,⟨t,by omega,gap,by omega⟩,Nat.le_refl _,Or.inl rfl⟩

end GP.Digits.Next
