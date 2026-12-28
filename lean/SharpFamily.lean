import LeafDegrees
namespace GP.Window
open GP.Rows GP.Marked
set_option maxHeartbeats 1700000

def loopRel (a : ℕ) : GP.Relation where
  edge x y := decide (x+1=y ∨ y+1=x ∨ (x=0 ∧ y=a+1) ∨ (y=0 ∧ x=a+1))
  sym := by intro x y; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  irr := by intro x; simp; omega

theorem seeds :
    feasible 1 [1,1] ∧ feasible 4 [2,2,2,2,0] ∧ feasible 5 [2,2,2,2,2,0] := by
  refine ⟨⟨⟨loopRel 0,[0,1]⟩,by decide,?_,rfl,List.Perm.refl _⟩,
    ⟨⟨loopRel 2,[0,1,2,3,5]⟩,by decide,?_,rfl,List.Perm.refl _⟩,
    ⟨⟨loopRel 3,[0,1,2,3,4,6]⟩,by decide,?_,rfl,List.Perm.refl _⟩⟩
  all_goals unfold sparse; decide

theorem stalk (b : ℕ) : feasible (1+b) (1::1::List.replicate b 2) := by
  induction b with
  | zero => exact seeds.1
  | succ b ih =>
    obtain ⟨G,nd,s,e,p⟩ := addLeaf ih
    refine ⟨G,nd,s,e,?_⟩
    rw [List.replicate_succ]
    exact p.trans (List.perm_middle (a:=2) (l₁:=[1,1]) (l₂:=List.replicate b 2)).symm

theorem branches {k d : ℕ} {l : Word} (h : feasible k (d::l)) (b : ℕ) :
    feasible (k+b) ((d+b)::(List.replicate b 1 ++ l)) := by
  induction b with
  | zero => exact h
  | succ b ih => rw [List.replicate_succ]; exact addLeaf ih

/-- Two cycles with an isolate, followed by brooms. -/
def signature (T t : ℕ) : Word :=
  if t=0 then (2+(T-5))::(List.replicate (T-5) 1 ++ [2,2,2,2,0])
  else if t=1 then (2+(T-4))::(List.replicate (T-4) 1 ++ [2,2,2,0])
  else t::(List.replicate (t-1) 1 ++ 1::List.replicate (T-t) 2)

theorem buildSig {T t : ℕ} (h : 5 ≤ T) (ht : t ≤ T) :
    feasible T (signature T t) := by
  unfold signature
  split
  · have w := branches seeds.2.2 (T-5)
    rwa [show 5+(T-5)=T by omega] at w
  split
  · have w := branches seeds.2.1 (T-4)
    rwa [show 4+(T-4)=T by omega] at w
  have w := branches (stalk (T-t)) (t-1)
  rwa [show 1+(T-t)+(t-1)=T by omega,show 1+(t-1)=t by omega] at w

theorem sigFacts {T t : ℕ} (h : 5 ≤ T) (ht : t ≤ T) :
    (signature T t).length = T+1 ∧ t ∈ signature T t ∧
    (0 ∈ signature T t ↔ t≤1) ∧
    IsGreatest {d | d ∈ signature T t} (if t≤1 then T-3+t else t) := by
  unfold signature
  split_ifs <;> try omega
  all_goals simp only [List.length_cons,List.length_append,List.length_replicate,
    List.length_nil,List.mem_cons,List.mem_append,List.mem_replicate,List.not_mem_nil,
    IsGreatest,upperBounds,Set.mem_setOf_eq]
  all_goals refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first | (intro a ha; simp_all only [ne_eq]; omega) | (simp <;> omega) | omega | (intro a ha; simp only [or_false] at ha; repeat' first | (rcases ha with ha|ha) | (rcases ha with ⟨_,ha⟩) | omega)

theorem sigCancel {T t u : ℕ} (h : 5 ≤ T) (ht : t ≤ T) (hu : u ≤ T)
    (p : (signature T t).Perm (signature T u)) : t = u := by
  obtain ⟨_,_,a,b⟩ := sigFacts h ht
  obtain ⟨_,_,c,d⟩ := sigFacts h hu
  have z := p.mem_iff (a:=0)
  have f := b.2 (p.mem_iff.mpr d.1)
  have g := d.2 (p.mem_iff.mp b.1)
  have hh : t ≤ 1 ↔ u ≤ 1 := a.symm.trans (z.trans c)
  by_cases ht : t≤1
  · rw [if_pos ht,if_pos (hh.mp ht)] at f g
    omega
  rw [if_neg ht,if_neg (mt hh.mpr ht)] at f g
  omega
end GP.Window
