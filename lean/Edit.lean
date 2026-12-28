import Fans
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


variable {R S T : Relation} {w : Word} {x y : Nat}

def pair (x y i j : Nat) := (i=x ∧ j=y) ∨ (i=y ∧ j=x)
instance (x y i j : Nat) : Decidable (pair x y i j) := by unfold pair;infer_instance

def setEdge (R : Relation) (x y : Nat) (val : Bool) : Relation where
  edge a b := if a=b then false else if pair x y a b then val else R.edge a b
  irr a := by simp
  sym a b := by
    have eq : pair x y a b ↔ pair x y b a := by unfold pair;omega
    by_cases h : a=b
    · subst b; rfl
    simp [h,Ne.symm h,eq,R.sym a b]

def common (R T : Relation) : Relation where
  edge a b := R.edge a b && T.edge a b
  irr a := by simp [R.irr]
  sym a b := by simp only [R.sym a b,T.sym a b]

structure Change (R S : Relation) (x y : Nat) : Prop where
  on : R.edge x y = true
  off : S.edge x y = false
  rest : ∀ i j, ¬pair x y i j → R.edge i j = S.edge i j

theorem cutEdge (h : R.edge x y=true) : Change R (setEdge R x y false) x y := by
  refine ⟨h,by simp [setEdge,pair],?_⟩
  intro i j no
  by_cases ij : i=j
  · subst j; simp [setEdge,R.irr]
  simp [setEdge,no,ij]

theorem putEdge (ne : x≠y) (h : R.edge x y=false) : Change (setEdge R x y true) R x y := by
  refine ⟨by simp [setEdge,ne,pair],h,?_⟩
  intro i j no
  by_cases ij : i=j
  · subst j; simp [setEdge,R.irr]
  simp [setEdge,no,ij]

theorem Change.ne (h : Change R S x y) : x≠y := by
  intro eq
  have on := h.on
  rw [eq,R.irr] at on
  contradiction

theorem Change.le (h : Change R S x y) (i j : Nat) (a : S.edge i j = true) :
    R.edge i j=true := by
  by_cases edit : pair x y i j
  · rcases edit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.on
    · rw [R.sym];exact h.on
  exact (h.rest i j edit).trans a

theorem Change.effect (h : Change R S x y) (nd : w.Nodup) (hx : x∈w) (hy : y∈w) :
    c R w 2 = c S w 2+1 ∧ c S w 3 ≤ c R w 3 ∧ c R w 3 ≤ c S w 3+(w.length-2) := by
  have yp := (List.mem_erase_of_ne (Ne.symm h.ne)).mpr hy
  let u := (w.erase x).erase y
  have p : w.Perm (x::y::u) :=
    (List.perm_cons_erase hx).trans (List.Perm.cons x (List.perm_cons_erase yp))
  obtain ⟨xn,tail⟩ := List.nodup_cons.mp (p.nodup nd)
  have yn := (List.nodup_cons.mp tail).1
  have xn' : x∉u := fun hu => xn (List.mem_cons_of_mem _ hu)
  have hy' : y∉x::u := by simp [yn,Ne.symm h.ne]
  have change : Insert R S x y u := by
    refine ⟨h.on,h.off,?_,?_⟩
    · intro a ha b hb
      apply h.rest
      have aa : a≠y := fun e => hy' (e ▸ ha)
      have bb : b≠y := fun e => hy' (e ▸ hb)
      unfold pair; omega
    · intro a ha b hb
      apply h.rest
      have aa : a≠x := fun e => xn (e ▸ ha)
      have bb : b≠x := fun e => xn (e ▸ hb)
      unfold pair; omega
  have add : Adds ⟨R,w⟩ ⟨S,w⟩ := ⟨x,y,u,p,p,change⟩
  refine ⟨?_,?_⟩
  · rw [perm R p,perm S p,derivative change 0,c0]
  · simpa only [Graph.size,b1] using add.effect 1

theorem Change.onSub (h : Change R S x y) (nd : w.Nodup) :
    c S w 2 ≤ c R w 2 ∧ c R w 2 ≤ c S w 2+1 := by
  by_cases inside : x∈w ∧ y∈w
  · have := (h.effect nd inside.1 inside.2).1
    omega
  have ag : Agrees R S w := by
    intro i hi j hj
    apply h.rest
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact inside ⟨hi,hj⟩
    · exact inside ⟨hj,hi⟩
  rw [same ag];omega

theorem subCount (R S : Relation) (w : Word)
    (h : ∀ i ∈ w, ∀ j ∈ w, R.edge i j=true → S.edge i j=true) :
    c R w 2 ≤ c S w 2 := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    have f : (w.filter (S.edge i)).filter (R.edge i) = w.filter (R.edge i) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro j hj
      cases eq : R.edge i j with
      | false => simp
      | true => simp [h i (by simp) j (by simp [hj]) eq]
    rw [edgeCons,edgeCons S]
    apply Nat.add_le_add (ih (fun a ha b hb => h a (by simp [ha]) b (by simp [hb])))
    rw [← f]
    exact List.length_filter_le _ _

theorem witnessEdge (R S : Relation) (w : Word) (lt : c S w 2 < c R w 2) :
    ∃ x ∈ w, ∃ y ∈ w, R.edge x y=true ∧ S.edge x y=false := by
  apply Classical.byContradiction
  intro hn
  apply Nat.not_lt_of_le _ lt
  apply subCount
  intro i hi j hj a
  cases b : S.edge i j with
  | true => rfl
  | false => exact False.elim (hn ⟨i,hi,j,hj,a,b⟩)


theorem Change.replace (h : Change R S x y) (i j : Nat) (p : pair x y i j) :
    R.edge i j=true ∧ S.edge i j=false := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h.on,h.off⟩
  · rw [R.sym,S.sym];exact ⟨h.on,h.off⟩

theorem Change.gain (h : Change R S x y) (t : T.edge x y=true) :
    Change (common R T) (common S T) x y := by
  refine ⟨by simp [common,h.on,t],by simp [common,h.off],?_⟩
  intro i j p
  simp [common,h.rest i j p]

theorem Change.keep (h : Change R S x y) (t : T.edge x y=false) :
    Agrees (common R T) (common S T) w := by
  intro i _ j _
  by_cases p : pair x y i j
  · have tt : T.edge i j=false := by
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact t
      · rw [T.sym];exact t
    simp [common,tt]
  simp [common,h.rest i j p]

theorem commonLeft (R T : Relation) (w : Word) :
    c (common R T) w 2 ≤ c R w 2 :=
  subCount _ _ _ (by intro i _ j _ h;exact (Bool.and_eq_true _ _ |>.mp h).1)

theorem commonRight (R T : Relation) (w : Word) :
    c (common R T) w 2 ≤ c T w 2 :=
  subCount _ _ _ (by intro i _ j _ h;exact (Bool.and_eq_true _ _ |>.mp h).2)

theorem saturated (nd : w.Nodup) (eq : c (common R T) w 2=c R w 2)
    (hx : x∈w) (hy : y∈w) (on : R.edge x y=true) : T.edge x y=true := by
  cases t : T.edge x y with
  | true => rfl
  | false =>
    have step := cutEdge on
    have loss := (step.effect nd hx hy).1
    have sub := commonLeft (setEdge R x y false) T w
    have keep := same (w:=w) (step.keep t) 2
    omega

theorem allSame (nd : w.Nodup) (eq : c (common R T) w 2=c R w 2)
    (sizes : c R w 2=c T w 2) : Agrees R T w := by
  have ag : Agrees (common T R) (common R T) w := by
    intro i _ j _;simp [common,Bool.and_comm]
  have rev : c (common T R) w 2=c T w 2 := (same ag 2).trans (eq.trans sizes)
  intro x hx y hy
  cases h : R.edge x y with
  | true => exact (saturated nd eq hx hy h).symm
  | false =>
    cases t : T.edge x y with
    | false => rfl
    | true => have := saturated nd rev hx hy t; rw [h] at this;contradiction

end GP.Digits
