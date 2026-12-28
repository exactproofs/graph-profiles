/- External specifications for the article. This module imports no paper code.
   All coordinates and permutations below are written in the order in the paper. -/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace Paper
open scoped Classical Topology
open Filter MeasureTheory Asymptotics
set_option autoImplicit false

-- Edge and clique counts. The range counts each attainable pair once.
def data {n : ℕ} (d : ℕ) (g : SimpleGraph (Fin n)) : ℕ × ℕ :=
  (g.edgeFinset.card, (g.cliqueFinset d).card)

def count (d n : ℕ) : ℝ := ((Set.range (@data n d)).ncard : ℝ)

def density {n : ℕ} (d : ℕ) (g : SimpleGraph (Fin n)) : ℝ × ℝ :=
  ((data d g).1 / (n.choose 2 : ℝ), (data d g).2 / (n.choose d : ℝ))

def domain (d : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ (n : ℕ → ℕ) (g : (j : ℕ) → SimpleGraph (Fin (n j))),
    Tendsto n atTop atTop ∧ Tendsto (fun j => density d (g j)) atTop (𝓝 z)}

def leading (d : ℕ) : ℝ := (volume (domain d)).toReal / (2 * (d.factorial : ℝ))

def AllOrders : Prop := ∀ d : ℕ, 3 ≤ d →
  domain d = {z | ∃ g : (n : ℕ) → SimpleGraph (Fin n),
    Tendsto (fun n => density d (g n)) atTop (𝓝 z)}

def signedStirling : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, j + 1 => signedStirling n j - n * signedStirling n (j+1)

def AreaZeta : Prop := ∀ d : ℕ, 3 ≤ d →
  leading d = ((d:ℝ)-2) / ((d+2).factorial : ℝ) *
    (1+((d:ℝ)-1) * (∑ j ∈ Finset.range (d-1),
        (signedStirling (d-1) (j+1):ℝ) * (riemannZeta ((d-j:ℕ):ℂ)).re))

def TwoTerms : Prop := ∀ d : ℕ, 3 ≤ d →
  (fun n : ℕ => count d n -
    (leading d * (n:ℝ)^(d+2) - ((d:ℝ)-2)*(n:ℝ)^(d+1)/(2*(d.factorial:ℝ))))
    =O[atTop] (fun n => (n:ℝ)^((d:ℝ)+1-min (1/3:ℝ) (1/((d:ℝ)-1))))

def MainLimit : Prop := ∀ d : ℕ, 3 ≤ d →
  Tendsto (fun n : ℕ => count d n / (n:ℝ)^(d+2)) atTop (𝓝 (leading d))

def SecondLimit : Prop := ∀ d : ℕ, 3 ≤ d →
  Tendsto (fun n : ℕ => (count d n - leading d*(n:ℝ)^(d+2))/(n:ℝ)^(d+1))
    atTop (𝓝 (-(((d:ℝ)-2)/(2*(d.factorial:ℝ)))))
end Paper
