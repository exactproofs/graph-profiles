import PaperTargets
namespace Reading
open GP.PaperTargets
def slack (r : ℕ) : ℕ → ℕ
 | 1 => 2
 | 2 => if r = 1 then 2 else 1
 | 3 => 1
 | 4 => if r = 1 then 1 else 0
 | _ => 0
def minimumOrder : Prop := ∀ d r T n : ℕ, 3 ≤ d → 1 ≤ r →
  ((W d n r T).Nonempty ↔ r+T+slack r T ≤ n)
def reservation : Prop := ∀ d r T n : ℕ, 3 ≤ d → 1 ≤ r →
  r+T+slack r T ≤ n → M d (n-(r+T+slack r T)) ≤ (W d n r T).ncard
end Reading
