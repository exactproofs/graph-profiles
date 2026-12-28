import PaperTargets
noncomputable section
namespace Reading
open GP.PaperTargets

/-- Attainability below the minimum order and a quantitative bound above it. -/
def sharp : Prop :=
  ∀ d r T n : ℕ, 3 ≤ d → 1 ≤ r → 5 ≤ T →
    (r+T ≤ n → M d (n-(r+T)) ≤ (W d n r T).ncard) ∧
    (n < r+T → W d n r T = ∅)
end Reading
