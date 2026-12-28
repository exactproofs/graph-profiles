import Statements
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

noncomputable section
namespace Paper
open scoped Classical Topology
open Filter
set_option autoImplicit false

def stepSize (j : ℕ) : ℝ := 1/((j:ℝ)+1)
def falling : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, u => falling k u * (1-((k:ℝ)+1)*u)
def ordinate (k j : ℕ) (x : ℝ) :=
  falling k (stepSize j)*x^(k+1)*((k+2:ℝ)-(k+1:ℝ)*(1+stepSize j)*x)
def Region : Prop := ∀ d : ℕ, 3 ≤ d → ∀ q y : ℝ,
  (q,y) ∈ domain d ↔
  (q = 1 ∧ y = 1) ∨ (0 ≤ q ∧ q < 1 ∧ y ≤ (Real.sqrt q)^d ∧
   ∃ (j : ℕ) (x : ℝ), x ∈ Set.Icc (1/(1+stepSize j)) 1 ∧
      2*x-(1+stepSize j)*x^2 = q ∧ ordinate (d-2) j x ≤ y)
end Paper
