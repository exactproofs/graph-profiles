import BProfiles
import ProfileRegion
import Mathlib.Data.Set.Card

/- The two graph models, with no bound on d or n. -/
noncomputable section
namespace GP.Joint
open scoped Classical
open GP.Affine.Boundary GP.Marked
set_option autoImplicit false
set_option maxHeartbeats 1500000

def asWeighted (R : GP.Relation) : Affine.Relation :=
  ⟨R.edge, R.sym, R.irr⟩

theorem near_cells (R : GP.Relation) (w : Word) (x : ℕ) :
    Affine.near (asWeighted R) (Profiles.cells w) (x,1) =
      Profiles.cells (w.filter (R.edge x)) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    simp only [Affine.near, Profiles.cells, List.map_cons, List.filter_cons, asWeighted] at *
    cases h : R.edge x y <;> simp [h,ih]

/-- At unit weights, the two recursions count identical subsets of positions.
    Equal labels are allowed. -/
theorem unit_counts (R : GP.Relation) (w : Word) (d : ℕ) :
    Affine.num (asWeighted R) (Profiles.cells w) d = (Rows.c R w d : ℝ) := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    induction w with
    | nil => simp [Profiles.cells]
    | cons x w hw =>
      change Affine.num (asWeighted R) ((x,1) :: Profiles.cells w) (d+1) = _
      rw [Affine.num_step,near_cells,hw,ih,Rows.cons,Nat.cast_add,one_mul]

/-- Every list model is realized on the positions, without identifying twins. -/
theorem to_simple (G : GP.Graph) (n : ℕ) (h : G.size = n) :
    ∃ S : SimpleGraph (Fin n), ∀ r : ℕ, Rows.c G.rel G.w r = (S.cliqueFinset r).card := by
  obtain ⟨S,hs⟩ := Profiles.realize_list (asWeighted G.rel) G.w n h
  refine ⟨S, fun r => ?_⟩
  have p := hs r
  rw [unit_counts] at p
  exact_mod_cast p

/-- The reverse translation uses a list of the vertices, labelled injectively. -/
theorem from_simple {n : ℕ} (S : SimpleGraph (Fin n)) :
    ∃ G : GP.Graph, G.size = n ∧
      ∀ r : ℕ, Rows.c G.rel G.w r = (S.cliqueFinset r).card := by
  let R : GP.Relation := ⟨(graphRel S).edge, (graphRel S).sym, (graphRel S).irr⟩
  let w := (Finset.univ : Finset (Fin n)).toList.map label
  refine ⟨⟨R,w⟩, ?_, ?_⟩
  · simp [GP.Graph.size,w]
  intro r
  have cells : Profiles.cells w = vertices (Fin n) := by
    simp only [w, Profiles.cells, vertices, List.map_map]
    rfl
  have p := unit_counts R w r
  rw [cells,show asWeighted R = graphRel S from rfl, num_cliqueFinset] at p
  change Rows.c R w r = _
  exact_mod_cast p.symm

def ordinaryPair {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : ℕ × ℕ :=
  (G.edgeFinset.card, (G.cliqueFinset d).card)

/-- Membership in a row is equivalent to attainment by an ordinary graph. -/
theorem row_iff (n E d q : ℕ) :
    Rows.Row n E d q ↔ ∃ G : SimpleGraph (Fin n), ordinaryPair d G = (E,q) := by
  constructor
  · rintro ⟨G,h,e,c⟩
    obtain ⟨S,hs⟩ := to_simple G n h
    refine ⟨S,?_⟩
    rw [ordinaryPair,Profiles.edges_two,← hs 2,← hs d,e,c]
  · rintro ⟨S,h⟩
    obtain ⟨G,hg,hc⟩ := from_simple S
    rw [ordinaryPair,Profiles.edges_two,Prod.mk.injEq] at h
    exact ⟨G,hg,(hc 2).trans h.1,(hc d).trans h.2⟩

def attained (n d : ℕ) : Set (ℕ × ℕ) := Set.range (@ordinaryPair n d)

theorem attained_eq (n d : ℕ) :
    attained n d = (spectrum free n d : Set (ℕ × ℕ)) := by
  ext ⟨E,q⟩
  change (∃ G : SimpleGraph (Fin n), ordinaryPair d G = (E,q)) ↔
    (E,q) ∈ spectrum free n d
  rw [← row_iff,member]
  simp [free,profile,Rows.Row]

/-- Distinct pairs counted once, with no normalization and no asymptotic limit. -/
theorem count_eq (n d : ℕ) : (attained n d).ncard = Rows.M n d := by
  rw [attained_eq,Set.ncard_coe_Finset,countFree]

end GP.Joint
end

#print axioms GP.Joint.near_cells
#print axioms GP.Joint.unit_counts
#print axioms GP.Joint.to_simple
#print axioms GP.Joint.from_simple
#print axioms GP.Joint.row_iff
#print axioms GP.Joint.attained_eq
#print axioms GP.Joint.count_eq
#check GP.Joint.row_iff
#check GP.Joint.count_eq
