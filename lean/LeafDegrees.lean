import WBlock
namespace GP.Window
open GP.Rows GP.Marked
set_option maxHeartbeats 1700000
def degree (G : Graph) (x : ℕ) := (G.w.filter (G.rel.edge x)).length
def degrees (G : Graph) := G.w.map (degree G)
def sparse (G : Graph) :=
  ∀ x ∈ G.w, ∀ y ∈ G.w, ∀ z ∈ G.w,
    G.rel.edge x y = true → G.rel.edge x z = true → G.rel.edge y z = false
def feasible (k : ℕ) (l : Word) : Prop :=
  ∃ G : Graph, G.w.Nodup ∧ sparse G ∧ c G.rel G.w 2 = k ∧ (degrees G).Perm l

def sprout (R : GP.Relation) (u : ℕ) : GP.Relation where
  edge
    | 0,0 => false
    | 0,y+1 => decide (y=u)
    | x+1,0 => decide (x=u)
    | x+1,y+1 => R.edge x y
  sym := by rintro (_|a) (_|b) <;> first | rfl | exact R.sym _ _
  irr := by rintro (_|a); rfl; exact R.irr a
def leaf (G : Graph) (u : ℕ) : Graph := ⟨sprout G.rel u, 0::G.w.map Nat.succ⟩

@[simp] theorem young (R : GP.Relation) (u x : ℕ) :
    (sprout R u).edge 0 (x+1) = decide (x=u) := rfl
@[simp] theorem old (R : GP.Relation) (u x : ℕ) :
    (sprout R u).edge (x+1) 0 = decide (x=u) := rfl
@[simp] theorem kept (R : GP.Relation) (u x y : ℕ) :
    (sprout R u).edge (x+1) (y+1) = R.edge x y := rfl

theorem leafSparse {G : Graph} (h : sparse G) (u : ℕ) : sparse (leaf G u) := by
  rintro (_|x) hx (_|y) hy (_|z) hz <;>
    simp [leaf,Relation.irr] at hx hy hz ⊢
  · rintro rfl rfl; exact G.rel.irr _
  · rintro rfl e rfl; rw [G.rel.irr] at e; contradiction
  · intro p e; subst x; intro eq; subst y; rw [G.rel.irr] at p; contradiction
  · exact h x hx y hy z hz

theorem newCount {G : Graph} (nd : G.w.Nodup) {u : ℕ} (hm : u ∈ G.w) :
    ((G.w.map Nat.succ).filter ((sprout G.rel u).edge 0)).length = 1 := by
  simp only [List.filter_map,Function.comp_def,young,List.length_map]
  rw [←List.toFinset_card_of_nodup (nd.filter _)]
  have q : (G.w.filter (fun x => decide (x = u))).toFinset = {u} := by
    ext x; simp; aesop
  rw [q,Finset.card_singleton]

theorem oldCount (G : Graph) (u x : ℕ) :
    degree (leaf G u) (x+1) = if x=u then degree G x+1 else degree G x := by
  by_cases e : x=u <;> simp [degree,leaf,List.filter_cons,List.filter_map,Function.comp_def,e]

theorem addLeaf {k d : ℕ} {l : Word} (h : feasible k (d::l)) :
    feasible (k+1) ((d+1)::1::l) := by
  obtain ⟨G,nd,s,e,p⟩ := h
  obtain ⟨u,hu,du⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_cons_self ..))
  have a := List.perm_cons_erase hu
  have b := a.map (degree G)
  rw [List.map_cons,du] at b
  have tail := (b.symm.trans p).cons_inv
  have g : ((G.w.erase u).map (fun x => degree (leaf G u) (x+1))) =
      (G.w.erase u).map (degree G) := by
    apply List.map_congr_left
    intro x hx
    rw [oldCount,if_neg]
    exact fun eq => (by subst x; exact nd.not_mem_erase hx)
  have f := newCount nd hu
  refine ⟨leaf G u,?_,leafSparse s u,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨by simp,nd.map Nat.succ_injective⟩
  · change c (sprout G.rel u) (0::G.w.map Nat.succ) 2 = _
    rw [edgeCons,f,relabel _ _ _ (kept G.rel u),e]
  have z : degree (leaf G u) 0 = 1 := by
    change ((0::G.w.map Nat.succ).filter ((sprout G.rel u).edge 0)).length = 1
    rw [List.filter_cons_of_neg (by rw [Relation.irr]; decide),f]
  change ((0::G.w.map Nat.succ).map (degree (leaf G u))).Perm _
  rw [List.map_cons,z,List.map_map]
  apply List.Perm.trans _ (List.Perm.swap _ _ _)
  apply List.Perm.cons
  apply (a.map _).trans
  simp only [List.map_cons,Function.comp_def,oldCount,if_pos rfl,du] at g ⊢
  rw [g]
  exact tail.cons _
end GP.Window
