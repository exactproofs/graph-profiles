import Positive
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


abbrev Atom := Nat × Nat
abbrev Stock := List Atom
def expand : Stock → Word
 | [] => []
 | (x,a)::s => List.replicate a x ++ expand s

theorem expandP {s t : Stock} (h : s.Perm t) : (expand s).Perm (expand t) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons p _ ih =>
    cases p; unfold expand;exact ih.append_left _
  | trans _ _ g h => exact g.trans h
  | swap p q s =>
    cases p; cases q
    simp only [expand,←List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem labels (s : Stock) {y : Nat} (h : y∈expand s) : ∃ p∈s, p.1=y := by
  induction s with
  | nil => simp [expand] at h
  | cons p s ih =>
    obtain ⟨x,a⟩ := p
    rw [expand] at h
    rcases List.mem_append.mp h with e|e
    · exact ⟨(x,a),by simp,(List.eq_of_mem_replicate e).symm⟩
    obtain ⟨p,hp,g⟩ := ih e
    exact ⟨p,List.mem_cons_of_mem _ hp,g⟩

theorem separated (R : Relation) (s : Stock) :
    (∃ u : Word, (expand s).length=total id u ∧ ∀ k, c R (expand s) k=elem u k) ∨
    (∃ x y a b t, s.Perm ((x,a)::(y,b)::t) ∧ R.edge x y=false) := by
  induction s with
  | nil =>
    left;refine ⟨[],rfl,?_⟩;intro k;cases k <;> rfl
  | cons p s ih =>
    obtain ⟨x,a⟩ := p
    rcases ih with ⟨u,n,w⟩ | ⟨i,j,b,g,t,h,ij⟩
    · by_cases edge : ∀ q∈s, R.edge x q.1=true
      · have ind : Independent R (List.replicate a x) := by
          intro i hi j hj
          rw [List.eq_of_mem_replicate hi,List.eq_of_mem_replicate hj,R.irr]
        have joined : Joined R (List.replicate a x) (expand s) := by
          intro i hi j hj
          obtain ⟨q,hq,rfl⟩ := labels s hj
          rw [List.eq_of_mem_replicate hi]
          exact edge q hq
        left; refine ⟨a::u,by simp [expand,n,total,Nat.add_comm],?_⟩
        intro k
        cases k with
        | zero => rw [c0,elemZero]
        | succ k => rw [expand,linearCount ind joined,List.length_replicate,w,w,elemStep]
      right
      apply Classical.byContradiction
      intro neg
      apply edge
      intro q hq
      obtain ⟨y,b⟩ := q
      cases h : R.edge x y with
      | true => rfl
      | false => exact False.elim (neg ⟨x,y,a,b,_,List.Perm.cons _ (List.perm_cons_erase hq),h⟩)
    right
    refine ⟨i,j,b,g,(x,a)::t,?_,ij⟩
    exact (List.Perm.cons _ h).trans ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _)))

def stretchBy (m : Nat) (s : Stock) : Stock := s.map fun p => (p.1,m*p.2)

theorem rep (a b x : Nat) : List.replicate (a+b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a h => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,h,List.cons_append]

theorem grow (m : Nat) (s : Stock) :
    expand (stretchBy m s)=blow m (expand s) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨x,a⟩ := p
    simp only [stretchBy,List.map_cons,expand] at *
    rw [ih]
    induction a with
    | zero => simp
    | succ a h =>
      rw [List.replicate_succ,List.cons_append,blow,←h,Nat.mul_succ,Nat.add_comm,
        rep,List.append_assoc]

theorem growFilter (m : Nat) (w : Word) (f : Nat → Bool) :
    (blow m w).filter f = blow m (w.filter f) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [blow,List.filter_append,ih,List.filter_cons]
    split
    · next h =>
      rw [List.filter_eq_self.mpr (fun i hi => by rw [List.eq_of_mem_replicate hi];exact h),blow]
    · next h =>
      rw [List.filter_eq_nil_iff.mpr (fun i hi => by rw [List.eq_of_mem_replicate hi];exact h),
        List.nil_append]

theorem addCopies (R : Relation) (a x : Nat) (w : Word) (k : Nat) :
    c R (List.replicate a x ++ w) (k+1) =
      c R w (k+1) + a*c R (w.filter (R.edge x)) k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : (List.replicate a x).filter (R.edge x)=[] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by rw [List.eq_of_mem_replicate hy,R.irr];decide)
    rw [List.replicate_succ,List.cons_append,cons,ih,List.filter_append,e,List.nil_append,
      Nat.succ_mul,Nat.add_assoc]

theorem growCount (R : Relation) (m : Nat) (w : Word) (k : Nat) :
    c R (blow m w) k = m^k*c R w k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    induction w with
    | nil => simp [blow]
    | cons x w g =>
      rw [blow,addCopies,g,growFilter,ih,cons R x w, Nat.mul_add, Nat.pow_succ]
      ac_rfl

end GP.Tri
