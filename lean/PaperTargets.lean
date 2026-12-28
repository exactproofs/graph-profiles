import OrdinaryCounts
import BLink
import AreaCounts
noncomputable section
namespace GP.Marked
open GP.Rows
def clique (G : Graph) (j : ℕ) := c G.rel G.w j
end GP.Marked

namespace GP.PaperTargets
open GP.Marked Filter
open scoped Topology
def M (d n : ℕ) := (Joint.attained n d).ncard

/-- All indices share the same vector, with no mark in the isomorphism test. -/
def W (d n r T : ℕ) : Set (ℕ × ℕ) :=
  {z | ∃ v : ℕ → ℕ, (v 2,v d) = z ∧ ∃ g : ℕ → Graph,
    (∀ i ≤ T, (g i).size = n ∧ (∀ j, 1 ≤ j → clique (g i) j = v j) ∧ book r i (g i)) ∧
    ∀ i ≤ T, ∀ j ≤ T, i ≠ j → ¬(g i).Iso (g j)}

def WindowTarget : Prop :=
  ∀ d : ℕ, 3≤d →
  (∀ n r T : ℕ, 1≤r → r+T+3≤n → M d (n-(r+T+3)) ≤ (W d n r T).ncard) ∧
  ∀ r T : ℕ → ℕ, (∀ n, 1≤r n) →
    (Tendsto (fun n => ((W d n (r n) (T n)).ncard:ℝ) / M d n) atTop (𝓝 1) ↔
      Tendsto (fun n => ((r n:ℝ)+T n)/n) atTop (𝓝 0))
end GP.PaperTargets
