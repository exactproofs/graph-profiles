import BProfiles
noncomputable section
namespace GP.Marked
open GP GP.Rows
open scoped Classical
def common (G : Graph) (S : Finset ℕ) :=
  G.w.toFinset.filter (fun v => ∀ s ∈ S, G.rel.edge v s = true)

/-- The graph feature is intrinsically stated in the graph model. Each marked label
    occurs exactly once, including all vertices in the common neighbourhood. -/
def book (r t : ℕ) (G : Graph) : Prop :=
  ∃ S : Finset ℕ, S.card = r ∧
    (∀ a ∈ S, G.w.count a = 1) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.rel.edge a b = true) ∧
    (common G S).card = t ∧
    (∀ a ∈ common G S, G.w.count a = 1) ∧
    ∀ a ∈ common G S, ∀ b ∈ common G S, G.rel.edge a b = false
end GP.Marked
