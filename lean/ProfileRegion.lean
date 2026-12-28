import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.Sublists
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Pairwise
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import WeightedCliques

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/- Ordinary graph limits and the region between the extremal curves. -/

/- ANum -/
/- Expansion of the weighted clique count as a sum.
   Use the original relation, population, neighbourhood and recursion. -/
set_option autoImplicit false
noncomputable section
namespace GP.Affine.Boundary
variable (R : Relation)
/-- product of the masses of `S` if the positions of `S` are pairwise adjacent, and zero otherwise -/
def wt (S : Pop) : ℝ :=
  if S.Pairwise (fun p q => R.edge p.1 q.1 = true) then (S.map Prod.snd).prod else 0

/-- sublists of a filtered list -/
theorem sum_filter (p : Cell → Bool) (f : Pop → ℝ) (w : Pop) (r : ℕ) :
    ((List.sublistsLen r w).map (fun S => if (∀ q ∈ S, p q = true) then f S else 0)).sum =
      ((List.sublistsLen r (w.filter p)).map f).sum := by
  induction w generalizing r f with
  | nil =>
    cases r with
    | zero => simp
    | succ r => simp
  | cons y w ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, List.map_map, ih]
      by_cases hy : p y = true
      · rw [List.filter_cons_of_pos hy, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
          List.map_map]
        congr 1
        rw [← ih (f ∘ List.cons y) r]
        congr 1
        apply List.map_congr_left
        intro S _
        have e : (∀ q ∈ y :: S, p q = true) ↔ (∀ q ∈ S, p q = true) := by
          constructor
          · intro h q hq; exact h q (List.mem_cons_of_mem _ hq)
          · intro h q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hy
            · exact h q hq
        simp only [Function.comp, e]
      · rw [List.filter_cons_of_neg hy]
        have : ((List.sublistsLen r w).map
            ((fun S => if (∀ q ∈ S, p q = true) then f S else 0) ∘ List.cons y)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨S, _, rfl⟩ := List.mem_map.mp hx
          simp [hy]
        rw [this, add_zero]

theorem num_eq_sum (w : Pop) (r : ℕ) :
    num R w r = ((List.sublistsLen r w).map (wt R)).sum := by
  induction r generalizing w with
  | zero => simp [num, wt]
  | succ r ih =>
    induction w with
    | nil => simp [num, walk]
    | cons x w hw =>
      have step : num R (x :: w) (r+1) = num R w (r+1) + x.2 * num R (near R w x) r := rfl
      rw [step, hw, ih, List.sublistsLen_succ_cons, List.map_append, List.sum_append, List.map_map]
      congr 1
      unfold near
      rw [← sum_filter (fun q => R.edge x.1 q.1) (wt R) w r, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro S _
      simp only [Function.comp, wt, List.pairwise_cons, List.map_cons, List.prod_cons]
      by_cases h1 : ∀ q ∈ S, R.edge x.1 q.1 = true
      · by_cases h2 : S.Pairwise (fun p q => R.edge p.1 q.1 = true)
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
      · rw [if_neg h1, if_neg (fun h => h1 h.1), mul_zero]

end GP.Affine.Boundary
end

/- ASoft -/
set_option autoImplicit false
noncomputable section
namespace GP.Affine.Boundary

theorem choose_map {α β : Type*} (f : α → β) (w : List α) (r : ℕ) :
    (w.map f).sublistsLen r = (w.sublistsLen r).map (List.map f) := by
  induction w generalizing r with
  | nil => cases r <;> simp
  | cons x w ih =>
    cases r with
    | zero => simp
    | succ r =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, ih, List.map_append, List.map_map]
      rfl

/-- Each pair of positions is used once, earlier position first. -/
def pairs (P : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | i :: t => (t.map (P i)).prod * pairs P t

def softWt (P : ℕ → ℕ → ℝ) (S : Pop) : ℝ :=
  (S.map Prod.snd).prod * pairs P (S.map Prod.fst)

theorem scale_prod (S : Pop) (p : ℕ → ℝ) :
    ((scale S p).map Prod.snd).prod = (S.map Prod.snd).prod * ((S.map Prod.fst).map p).prod := by
  induction S with
  | nil => simp [scale]
  | cons x S ih =>
    change x.2 * p x.1 * ((scale S p).map Prod.snd).prod = _
    rw [ih]
    simp only [List.map_cons, List.prod_cons]
    ring

theorem softWt_step (P : ℕ → ℕ → ℝ) (x : Cell) (S : Pop) :
    softWt P (x :: S) = x.2 * softWt P (scale S (P x.1)) := by
  unfold softWt
  rw [scale_prod]
  have h : (scale S (P x.1)).map Prod.fst = S.map Prod.fst := by
    rw [scale, List.map_map]
    rfl
  rw [h, List.map_cons, List.map_cons, List.prod_cons, pairs]
  ring

/-- No symmetry, positivity or distinctness hypotheses. -/
theorem soft_eq_sum (P : ℕ → ℕ → ℝ) (w : Pop) (r : ℕ) :
    soft P w r = ((List.sublistsLen r w).map (softWt P)).sum := by
  induction r generalizing w with
  | zero => simp [soft, softWt, pairs]
  | succ r ih =>
    induction w with
    | nil => simp [soft, softWalk]
    | cons x w hw =>
      rw [soft_step, hw, ih, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
        List.map_map]
      congr 1
      unfold scale
      rw [choose_map, List.map_map, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro S _
      exact (softWt_step P x S).symm

end GP.Affine.Boundary
end

/- ASets -/
set_option autoImplicit false
namespace GP.Affine.Boundary
variable {α : Type*} [DecidableEq α]

/-- Every r-subset of the enumerated vertices occurs, including the empty subset. -/
theorem subsets {w : List α} (hw : w.Nodup) (r : ℕ) :
    ((w.sublistsLen r).map List.toFinset).toFinset = w.toFinset.powersetCard r := by
  ext t
  rw [List.mem_toFinset, List.mem_map, Finset.mem_powersetCard]
  constructor
  · rintro ⟨S, h, rfl⟩
    obtain ⟨hs, hl⟩ := List.mem_sublistsLen.mp h
    exact ⟨fun _ ha => List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp ha)),
      (List.toFinset_card_of_nodup (hs.nodup hw)).trans hl⟩
  · rintro ⟨sub, card⟩
    let S := w.filter (fun v => decide (v ∈ t))
    have hs : S.Sublist w := List.filter_sublist w
    have eq : S.toFinset = t := by
      ext v
      simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact and_iff_right_of_imp fun h => List.mem_toFinset.mp (sub h)
    refine ⟨S, List.mem_sublistsLen.mpr ⟨hs, ?_⟩, eq⟩
    rw [← List.toFinset_card_of_nodup (hs.nodup hw), eq, card]

/-- Passing from lists to sets creates no multiplicity. -/
theorem subsets_nodup {w : List α} (hw : w.Nodup) (r : ℕ) :
    ((w.sublistsLen r).map List.toFinset).Nodup := by
  change (↑((w.sublistsLen r).map List.toFinset) : Multiset (Finset α)).Nodup
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  change ((w.sublistsLen r).map List.toFinset).toFinset.card =
    ((w.sublistsLen r).map List.toFinset).length
  rw [subsets hw, Finset.card_powersetCard, List.toFinset_card_of_nodup hw,
      List.length_map, List.length_sublistsLen]

end GP.Affine.Boundary

/- AGraph -/
set_option autoImplicit false
noncomputable section
namespace GP.Affine.Boundary
open scoped Classical

variable {α : Type*} [Fintype α] (G : SimpleGraph α)

/-- Encode a finite vertex type without assuming a numbered vertex set. -/
def label (v : α) : ℕ := (Fintype.equivFin α v).val

theorem label_inj : Function.Injective (label (α := α)) :=
  fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)

def graphRel : Relation where
  edge a b := decide (∃ i j : α, label i = a ∧ label j = b ∧ G.Adj i j)
  sym a b := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor <;> rintro ⟨i, j, hi, hj, h⟩ <;> exact ⟨j, i, hj, hi, h.symm⟩
  irr a := by
    apply decide_eq_false
    rintro ⟨i, j, hi, hj, h⟩
    exact h.ne (label_inj (hi.trans hj.symm))

theorem graphRel_adj (i j : α) :
    (graphRel G).edge (label i) (label j) = true ↔ G.Adj i j := by
  simp only [graphRel, decide_eq_true_eq, label_inj.eq_iff]
  simp

def unitCell (v : α) : Cell := (label v, 1)
variable [DecidableEq α] [DecidableRel G.Adj]

def indicator (t : Finset α) : ℝ := if G.IsClique (t : Set α) then 1 else 0

theorem weight_unit {S : List α} (hs : S.Nodup) :
    wt (graphRel G) (S.map unitCell) = indicator G S.toFinset := by
  have equ : (S.map unitCell).Pairwise
      (fun p q => (graphRel G).edge p.1 q.1 = true) ↔ G.IsClique (S.toFinset : Set α) := by
    rw [List.pairwise_map, SimpleGraph.isClique_iff,
      List.pairwise_iff_coe_toFinset_pairwise hs G.symm]
    simp only [unitCell, graphRel_adj]
  have one : ((S.map unitCell).map Prod.snd).prod = 1 := by
    simp [unitCell, List.map_map, Function.comp_def]
  unfold wt indicator
  simp only [one, equ]

theorem sum_indicator (r : ℕ) :
    (∑ t ∈ (Finset.univ : Finset α).powersetCard r, indicator G t) =
       ((G.cliqueFinset r).card : ℝ) := by
  have eq : ((Finset.univ : Finset α).powersetCard r).filter
      (fun t : Finset α => G.IsClique (t : Set α)) = G.cliqueFinset r := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, and_comm]
  unfold indicator
  rw [← Finset.sum_filter, eq]
  simp

def vertices (α : Type*) [Fintype α] : Pop :=
  (Finset.univ : Finset α).toList.map unitCell

/-- All orders, including r = 0 and r larger than the number of vertices. -/
theorem num_cliqueFinset (r : ℕ) :
    num (graphRel G) (vertices α) r = ((G.cliqueFinset r).card : ℝ) := by
  let w := (Finset.univ : Finset α).toList
  have hw : w.Nodup := Finset.nodup_toList _
  have full : w.toFinset = Finset.univ := Finset.toList_toFinset _
  rw [num_eq_sum, vertices, choose_map, List.map_map, ← sum_indicator]
  have hh := List.sum_toFinset (indicator G) (subsets_nodup hw r)
  rw [subsets hw, full, List.map_map] at hh
  rw [hh]
  congr 1
  apply List.map_congr_left
  intro S hs
  exact weight_unit G ((List.mem_sublistsLen.mp hs).1.nodup hw)

omit [DecidableEq α] in
theorem vertices_ok : OK (vertices α) := by
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  exact zero_le_one

omit [DecidableEq α] in
theorem vertices_mass : mass (vertices α) = (Fintype.card α : ℝ) := by
  simp [mass, add, vertices, unitCell, List.map_map, Function.comp_def]

/-- A statement entirely in terms of a finite SimpleGraph and its clique counts. -/
theorem simple_density {s k : ℕ} {a b : ℝ} (order : 2 ≤ k)
    (pa : 0 < a) (lo : 0 ≤ b) (hi : b ≤ a) (n : (Fintype.card α : ℝ) = s*a+b)
    (e : ((G.cliqueFinset 2).card : ℝ) = (s:ℝ)*(s-1)/2*a^2+s*a*b) :
    (s.choose (k+1):ℝ)*a^(k+1) + s.choose k*a^k*b ≤ ((G.cliqueFinset (k+1)).card : ℝ) := by
  rw [← num_cliqueFinset G]
  exact density (graphRel G) vertices_ok order pa lo hi (vertices_mass.trans n)
    ((num_cliqueFinset G 2).trans e)

/-- The parameters exist simultaneously for every order. -/
theorem simple_all [Nonempty α] :
    ∃ (s : ℕ) (a b : ℝ), 1 ≤ s ∧ 0 < a ∧ 0 ≤ b ∧ b ≤ a ∧
      (Fintype.card α : ℝ) = s*a+b ∧
      ((G.cliqueFinset 2).card : ℝ) = (s:ℝ)*((s:ℝ)-1)/2*a^2+s*a*b ∧
      ∀ k : ℕ, 2 ≤ k →
        (s.choose (k+1):ℝ)*a^(k+1) + s.choose k*a^k*b ≤ ((G.cliqueFinset (k+1)).card : ℝ) := by
  have pos : 0 < mass (vertices α) := by
    rw [vertices_mass]
    exact_mod_cast Fintype.card_pos
  obtain ⟨s,a,b,c,p,l,h,N,E,_⟩ := allDensities (graphRel G) vertices_ok pos
  rw [vertices_mass] at N
  rw [num_cliqueFinset] at E
  exact ⟨s,a,b,c,p,l,h,N,E,fun _ ord => simple_density G ord p l h N E⟩

end GP.Affine.Boundary
end

/- AStirling -/
set_option autoImplicit false
noncomputable section
namespace GP.Affine.Boundary

/-- Signed Stirling numbers of the first kind, in the falling-factorial convention. -/
def stir : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, j+1 => stir n j - (n : ℤ) * stir n (j+1)

/-- Reversing the row of the triangular array gives the coefficients of the product.
    The extra entry at index k+1 is zero. -/
theorem reversed (k i : ℕ) (h : i ≤ k+1) : coeff k i = stir (k+1) (k+1-i) := by
  induction k generalizing i with
  | zero =>
    interval_cases i <;> norm_num [coeff, stir]
  | succ k ih =>
    by_cases last : i = k+2
    · subst i
      rw [coeffOut (by omega), Nat.sub_self, stir]
    have hi : k+1+1-i = (k+1-i)+1 := by omega
    rw [hi, stir, Nat.cast_add, Nat.cast_one, ← ih i (by omega)]
    cases i with
    | zero =>
      have hz : stir (k+1) (k+1-0+1) = 0 := by
        -- Above the diagonal, the recurrence gives zero.
        simp only [Nat.sub_zero]
        suffices aux : ∀ n j : ℕ, n < j → stir n j = 0 from aux _ _ (by omega)
        intro n
        induction n with
        | zero => intro j hj; cases j <;> first | omega | rfl
        | succ n hn =>
          intro j hj
          cases j with
          | zero => omega
          | succ j => rw [stir, hn j (by omega), hn (j+1) (by omega), mul_zero, sub_zero]
      rw [hz, mul_zero, sub_zero, coeffZero, coeffZero]
    | succ i =>
      rw [show k+1-(i+1)+1 = k+1-i by omega, ← ih i (by omega), coeff]

/-- Formula (8) with d = k + 2 and signed Stirling index j + 1. -/
theorem stirlingExpansion (k : ℕ) :
    expandZ Z k 2 = ∑ j ∈ Finset.range (k+1), (stir (k+1) (j+1) : ℝ) * Z (k+2-j) := by
  rw [expandFinite, ← Finset.sum_range_reflect
    (fun j => (stir (k+1) (j+1) : ℝ) * Z (k+2-j)) (k+1)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [reversed k i (by omega), show k+1-1-i+1 = k+1-i by omega,
    show k+2-(k+1-1-i) = 2+i by omega]

theorem seriesStirling (k : ℕ) :
    HasSum (fun j => (u j)^2 * prodP k (u j))
      (∑ j ∈ Finset.range (k+1), (stir (k+1) (j+1) : ℝ) * Z (k+2-j)) := by
  rw [← stirlingExpansion]
  exact zetaProduct k 2 (by decide)

theorem volumeStirling (k : ℕ) :
    volumeZ k = (k:ℝ)/((k+4).factorial:ℝ) *
      (1+((k:ℝ)+1)*(∑ j ∈ Finset.range (k+1), (stir (k+1) (j+1):ℝ) * Z (k+2-j))) := by
  rw [volumeZ, stirlingExpansion]

end GP.Affine.Boundary
end

/- AAreaQ -/
set_option autoImplicit false
noncomputable section
namespace GP.Affine.Boundary
open Set Filter Topology

/-- On 0 ≤ q < 1 this is the attained minimum of the normalized clique count. -/
def values (k : ℕ) (q : ℝ) : Set ℝ :=
  {z | ∃ (R : Relation) (w : Pop), OK w ∧ mass w = 1 ∧ 2*num R w 2 = q ∧
    ((k+2).factorial : ℝ)*num R w (k+2) = z}

def lower (k : ℕ) (q : ℝ) := sInf (values k q)

theorem least_on_strip {k j : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ strip j) :
    IsLeast (values k (abscissa j x)) (curve k j x) := by
  obtain ⟨w,ok,n,e,h⟩ := curveSharp hx
  refine ⟨⟨different,w,ok,n,e,h k⟩, ?_⟩
  rintro _ ⟨R,v,g,m,f,rfl⟩
  obtain ⟨p,l,r,N⟩ := onStrip hx
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ (k+2).factorial)
  exact density R g (by omega : 2 ≤ k+1) p l r (m.trans N) (by unfold abscissa at f; linarith)

theorem lower_curve {k j : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ strip j) :
    lower k (abscissa j x) = curve k j x := (least_on_strip hk hx).csInf_eq

theorem lower_attained {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : q ∈ Ico (0:ℝ) 1) :
    IsLeast (values k q) (lower k q) := by
  obtain ⟨j,x,hx,rfl⟩ := stripCover hq.1 hq.2
  rw [lower_curve hk hx]
  exact least_on_strip hk hx

theorem strip_interval (j : ℕ) : uIcc (1/(1+u j)) 1 = strip j := by
  apply uIcc_of_le
  have p : 0 < u j := by unfold u; positivity
  exact (div_le_iff₀ (by positivity : 0 < 1+u j)).mpr (by linarith)

/-- Invert the decreasing branch, including its endpoint of zero derivative. -/
def invBranch (j : ℕ) (q : ℝ) :=
  (1 + Real.sqrt (1 - (1+u j)*q)) / (1+u j)

theorem invBranch_eq {j : ℕ} {x : ℝ} (hx : x ∈ strip j) :
    invBranch j (abscissa j x) = x := by
  have p : 0 < 1+u j := by unfold u; positivity
  have h : 0 ≤ x*(1+u j)-1 := sub_nonneg.mpr ((div_le_iff₀ p).mp hx.1)
  unfold invBranch
  rw [abscissaEq, show 1 - (1+u j)*(2*x-(1+u j)*x^2) = (x*(1+u j)-1)^2 by ring,
      Real.sqrt_sq h, div_eq_iff p.ne']
  ring

theorem lower_continuous {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    ContinuousOn (lower k) (abscissa j '' strip j) := by
  have hc : Continuous (fun q => curve k j (invBranch j q)) := by
    simp_rw [normalizedCurve]
    unfold invBranch
    fun_prop
  apply hc.continuousOn.congr
  rintro _ ⟨x,hx,rfl⟩
  simp only [lower_curve hk hx, invBranch_eq hx]

theorem lower_substitution {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (∫ q in (1-u j)..(1-u (j+1)), lower k q) = lowerArea k j := by
  have cont : Continuous (deriv (abscissa j)) := by
    rw [show deriv (abscissa j) = fun x => -2*((1+u j)*x-1)
      from funext (fun x => (abscissaDeriv j x).deriv)]
    fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv' (a := 1/(1+u j)) (b := 1)
    (f := abscissa j) (f' := deriv (abscissa j)) (g := lower k)
    (fun x _ => (abscissaDeriv j x).differentiableAt.hasDerivAt)
    cont.continuousOn (by rw [strip_interval]; exact lower_continuous hk j)
  rw [(stripEndpoints j).1, (stripEndpoints j).2] at h
  rw [intervalIntegral.integral_symm, ← h, ← intervalIntegral.integral_neg, lowerArea]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [strip_interval] at hx
  simp only [Function.comp_apply, lower_curve hk hx, mul_neg]

def upper (k : ℕ) (q : ℝ) := (Real.sqrt q)^(k+2)

theorem upper_substitution (k : ℕ) :
    (∫ q in (0:ℝ)..1, upper k q) = upperArea k := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (f := fun x : ℝ => x^2) (f' := fun x => 2*x) (g := upper k)
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (by fun_prop) (by unfold upper; fun_prop)
  simp only [zero_pow (by decide : 2 ≠ 0), one_pow] at h
  rw [← h, upperArea]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [Function.comp_apply, upper, Real.sqrt_sq hx.1]

theorem inDensities {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n => ((∫ q in (0:ℝ)..1, upper k q) -
      ∑ j ∈ Finset.range n, ∫ q in (1-u j)..(1-u (j+1)), lower k q) /
      (2*((k+2).factorial:ℝ))) atTop (𝓝 (volumeZ k)) := by
  simp_rw [upper_substitution, lower_substitution hk]
  exact volumeFromCurves k

end GP.Affine.Boundary
end

/- AFraction -/
set_option autoImplicit false
noncomputable section
namespace GP.Affine.Boundary

/-- The lower curve bounds the actual sum of products for fractional edge weights. -/
theorem lower_fractional {k : ℕ} (hk : 1 ≤ k) (P : ℕ → ℕ → ℝ)
    (pr : Allowed P) {w : Pop} (ok : OK w) (m : mass w = 1) :
    lower k (2*((w.sublistsLen 2).map (softWt P)).sum) ≤
      ((k+2).factorial : ℝ)*((w.sublistsLen (k+2)).map (softWt P)).sum := by
  obtain ⟨R,v,g,n,h⟩ := fractionalRepresentation P pr ok
  have one := n.trans m
  have q : 2*num R v 2 ∈ Set.Ico (0:ℝ) 1 := by
    refine ⟨mul_nonneg (by norm_num) (num_pos R g _), ?_⟩
    have e := (strictMass R g).2 (by rw [one]; norm_num)
    simpa [one] using e
  rw [← soft_eq_sum, ← soft_eq_sum, ← h, ← h]
  exact (lower_attained hk q).2 ⟨R,v,g,one,rfl,rfl⟩

/-- At a Turán knot closed parameter ranges need not give a unique index s. -/
theorem two_indices :
    (2:ℝ) = 2*1+0 ∧ ref2 2 1 0 = 1 ∧ (2:ℝ) = 1*1+1 ∧ ref2 1 1 1 = 1 := by
  norm_num [ref2,choose2]

end GP.Affine.Boundary
end

/- AIntegralQ -/
set_option autoImplicit false
noncomputable section
namespace GP.Affine.Boundary
open MeasureTheory Set Filter Topology

theorem lower_nonneg (k : ℕ) (q : ℝ) : 0 ≤ lower k q := by
  apply Real.sInf_nonneg
  rintro _ ⟨R,w,g,_,_,rfl⟩
  exact mul_nonneg (by positivity) (num_pos R g _)

theorem integrable_strip {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    IntervalIntegrable (lower k) volume (1-u j) (1-u (j+1)) := by
  apply ContinuousOn.intervalIntegrable
  apply (lower_continuous hk j).mono
  have hc : ContinuousOn (abscissa j) (strip j) :=
    (continuous_iff_continuousAt.mpr (fun x => (abscissaDeriv j x).continuousAt)).continuousOn
  rw [← (stripEndpoints j).1, ← (stripEndpoints j).2]
  unfold strip at *
  have p : 0 < u j := by unfold u; positivity
  have l : 1/(1+u j) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+u j)).mpr (by linarith)
  exact hc.surjOn_uIcc ⟨l,le_rfl⟩ ⟨le_rfl,l⟩

def qEnd (j : ℕ) := 1-u j
theorem endZero : qEnd 0 = 0 := by simp [qEnd,u]
theorem endMem (j : ℕ) : qEnd j ∈ Icc (0:ℝ) 1 := by
  unfold qEnd u
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr (by linarith))
  · exact sub_le_self _ (by positivity)

theorem full_lower {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (lower k) (Ioc 0 1) ∧ (∫ q in Ioc (0:ℝ) 1, lower k q) =
      2/den k*(3-((k:ℝ)+1)*k*expandZ Z k 2) := by
  have t : Tendsto qEnd atTop (𝓝 1) := by
    have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [qEnd] using (tendsto_const_nhds (x := (1:ℝ))).sub hu
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hc : AECover μ atTop (fun j => Ioc 0 (qEnd j)) :=
    aecover_Ioc_of_Ioc (tendsto_const_nhds (x := (0:ℝ))) t
  have res (j : ℕ) : μ.restrict (Ioc 0 (qEnd j)) =
      (volume : Measure ℝ).restrict (Ioc 0 (qEnd j)) := by
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_subset_Ioc_right (endMem j).2)]
  have fi (n : ℕ) : IntegrableOn (lower k) (Ioc 0 (qEnd n)) μ := by
    rw [IntegrableOn, res]
    have h := IntervalIntegrable.trans_iterate (a := qEnd) (n := n)
      (fun i _ => integrable_strip hk i)
    rw [endZero] at h
    exact h.1
  have hn : ∀ᵐ q ∂μ, 0 ≤ lower k q := ae_of_all _ (lower_nonneg k)
  have hl : Tendsto (fun n => ∫ q in Ioc (0:ℝ) (qEnd n), lower k q ∂μ) atTop
      (𝓝 (2/den k*(3-((k:ℝ)+1)*k*expandZ Z k 2))) := by
    have eq (n : ℕ) : (∫ q in Ioc (0:ℝ) (qEnd n), lower k q ∂μ) =
        ∑ j ∈ Finset.range n, piece k j := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := qEnd) (n := n)
        (fun i _ => integrable_strip hk i)
      rw [endZero, intervalIntegral.integral_of_le (endMem n).1] at h
      rw [res, ← h]
      simp_rw [qEnd, lower_substitution hk, lowerPiece]
    simp_rw [eq]
    exact piecesLimit k
  have hint := hc.integrable_of_integral_tendsto_of_nonneg_ae _ fi hn hl
  exact ⟨hint,hc.integral_eq_of_tendsto _ hint hl⟩

theorem integral_formula {k : ℕ} (hk : 1 ≤ k) :
    (∫ q in Ioc (0:ℝ) 1, (upper k - lower k) q) / (2*((k+2).factorial:ℝ)) = volumeZ k := by
  have hu : Continuous (upper k) := by unfold upper; fun_prop
  have a := upper_substitution k
  rw [intervalIntegral.integral_of_le zero_le_one, upperPiece] at a
  rw [integral_sub' (hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (full_lower hk).1, a, (full_lower hk).2]
  exact areaAlgebra k

end GP.Affine.Boundary
end

/- ARegion -/
set_option autoImplicit false
noncomputable section
namespace GP.Affine.Boundary
open MeasureTheory Set

theorem prod_unit (k j : ℕ) : prodP k (u j) ∈ Icc (0:ℝ) 1 := by
  have p (i : ℕ) : 0 ≤ prodP i (u j) := by
    have e := normalizedBlock i j 1
    simp only [one_pow, mul_one] at e
    rw [← e]
    unfold block u
    positivity
  refine ⟨p k, ?_⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [prodP]
    exact (mul_le_of_le_one_right (p k) (sub_le_self 1 (by unfold u; positivity))).trans ih

/-- Order the two analytic curves. This uses no upper extremal theorem. -/
theorem ordered {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : q ∈ Ico (0:ℝ) 1) :
    lower k q ≤ upper k q := by
  obtain ⟨j,x,hx,rfl⟩ := stripCover hq.1 hq.2
  let t := (1+u j)*x - 1
  have p : 0 < 1+u j := by unfold u; positivity
  have px : 0 < x := lt_of_lt_of_le (by positivity : 0 < 1/(1+u j)) hx.1
  have ht : t ≤ 1 := by
    have uj : u j ≤ 1 := sub_nonneg.mp (endMem j).1
    unfold t
    linarith [mul_le_of_le_one_right p.le hx.2]
  have F : abscissa j x = x*(1 + -t) := by unfold t; rw [abscissaEq]; ring
  have b : ((k:ℝ)+2) - ((k:ℝ)+1)*(1+u j)*x ≤ (1 + -t)^(k+1) := by
    have e := one_add_mul_le_pow (by linarith : -2 ≤ -t) (k+1)
    push_cast at e
    unfold t at *
    linarith
  have hq1 : Real.sqrt (abscissa j x) ≤ 1 :=
    (Real.sqrt_le_one.mpr hq.2.le)
  rw [lower_curve hk hx, normalizedCurve, upper]
  calc
    _ ≤ prodP k (u j)*x^(k+1)*(1 + -t)^(k+1) :=
      mul_le_mul_of_nonneg_left b (mul_nonneg (prod_unit k j).1 (by positivity))
    _ = prodP k (u j)*(abscissa j x)^(k+1) := by rw [F,mul_pow,mul_assoc]
    _ ≤ (abscissa j x)^(k+1) :=
      mul_le_of_le_one_left (pow_nonneg hq.1 _) (prod_unit k j).2
    _ = Real.sqrt (abscissa j x)^(2*(k+1)) := by rw [pow_mul, Real.sq_sqrt hq.1]
    _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg _) hq1 (by omega)

def region (k : ℕ) : Set (ℝ × ℝ) :=
  regionBetween (lower k) (upper k) (Ico 0 1)

/-- Lebesgue area of the band in (q,y)-coordinates, before dividing by 2 d!. -/
theorem region_measure {k : ℕ} (hk : 1 ≤ k) :
    volume (region k) = ENNReal.ofReal ((2*((k+2).factorial:ℝ)) * volumeZ k) := by
  have eq : (volume : Measure ℝ).restrict (Ico 0 1) =
      (volume : Measure ℝ).restrict (Ioc 0 1) := Measure.restrict_congr_set Ico_ae_eq_Ioc
  have a : IntegrableOn (lower k) (Ico 0 1) := by
    rw [IntegrableOn, eq]
    exact (full_lower hk).1
  have hu : Continuous (upper k) := by unfold upper; fun_prop
  have b : IntegrableOn (upper k) (Ico 0 1) := hu.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have h := volume_regionBetween_eq_integral a b measurableSet_Ico (fun _ hx => ordered hk hx)
  rw [eq, (div_eq_iff (by positivity : (2*((k+2).factorial:ℝ)) ≠ 0)).mp (integral_formula hk),
    mul_comm (volumeZ k)] at h
  exact h

/-- No negative value is truncated by ENNReal.ofReal in region_measure. -/
theorem normalized_area {k : ℕ} (hk : 1 ≤ k) :
    (volume (region k)).toReal / (2*((k+2).factorial:ℝ)) = volumeZ k := by
  have pos : 0 ≤ ∫ q in Ioc (0:ℝ) 1, (upper k - lower k) q := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ico).mpr
      (ae_of_all _ (fun q hq => sub_nonneg.mpr (ordered hk hq))))
  have nonneg : 0 ≤ volumeZ k := by
    rw [← integral_formula hk]
    exact div_nonneg pos (by positivity)
  have pd : 0 < 2*((k+2).factorial:ℝ) := by positivity
  rw [region_measure hk, ENNReal.toReal_ofReal (mul_nonneg pd.le nonneg),
      mul_div_cancel_left₀ _ pd.ne']

theorem region_stirling {k : ℕ} (hk : 1 ≤ k) :
    volume (region k) = ENNReal.ofReal ((2*((k+2).factorial:ℝ)) *
      ((k:ℝ)/((k+4).factorial:ℝ) *
      (1+((k:ℝ)+1)*(∑ j ∈ Finset.range (k+1), (stir (k+1) (j+1):ℝ) * Z (k+2-j))))) := by
  rw [region_measure hk, volumeStirling]

end GP.Affine.Boundary
end

namespace GP.Affine.Boundary
#print axioms sum_filter
#print axioms num_eq_sum
#print axioms choose_map
#print axioms scale_prod
#print axioms softWt_step
#print axioms soft_eq_sum
#print axioms subsets
#print axioms subsets_nodup
#print axioms label_inj
#print axioms graphRel_adj
#print axioms weight_unit
#print axioms sum_indicator
#print axioms num_cliqueFinset
#print axioms vertices_ok
#print axioms vertices_mass
#print axioms simple_density
#print axioms simple_all
#print axioms reversed
#print axioms stirlingExpansion
#print axioms seriesStirling
#print axioms volumeStirling
#print axioms least_on_strip
#print axioms lower_curve
#print axioms lower_attained
#print axioms strip_interval
#print axioms invBranch_eq
#print axioms lower_continuous
#print axioms lower_substitution
#print axioms upper_substitution
#print axioms inDensities
#print axioms lower_fractional
#print axioms two_indices
#print axioms lower_nonneg
#print axioms integrable_strip
#print axioms endZero
#print axioms endMem
#print axioms full_lower
#print axioms integral_formula
#print axioms prod_unit
#print axioms ordered
#print axioms region_measure
#print axioms normalized_area
#print axioms region_stirling
end GP.Affine.Boundary

/- Ordinary graph limits. -/
/- PBound -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace GP.Profiles
open GP.Affine GP.Affine.Boundary Set Filter Topology

variable (R : Relation)
def count (w : Pop) (d : ℕ) := (d.factorial : ℝ) * num R w d

theorem count_step (w : Pop) (d : ℕ) :
    count R w (d+1) = add w (fun x => count R (near R w x) d) := by
  have mul (f : Cell → ℝ) (a : ℝ) :
      add w (fun x => a * f x) = a * add w f := by
    simpa using lin w f f a 0
  unfold count
  rw [mul,starOne,Nat.factorial_succ]
  push_cast
  ring

theorem count_two (w : Pop) : count R w 2 = 2*num R w 2 := by
  norm_num [count,Nat.factorial]

include R in
theorem mass_nn {w : Pop} (ok : OK w) : 0 ≤ mass w := by
  rw [← num_one R]; exact num_pos R ok _

theorem near_edges {w : Pop} (ok : OK w) (x : Cell) :
    num R (near R w x) 2 ≤ num R w 2 := by
  induction w with
  | nil => exact le_rfl
  | cons y w ih =>
    have t := ok_tail ok
    have e := ih t
    have a := ok y (by simp)
    have b := mass_nn R (ok_near R t y)
    rw [num_step R _ _ 1, num_one]
    unfold near at e ⊢
    rw [List.filter_cons]
    split
    · rw [num_step R _ _ 1, num_one]
      exact add_le_add e (mul_le_mul_of_nonneg_left
        (by change mass (near R (near R w x) y) ≤ mass (near R w y)
            rw [nearComm]; exact massSub R (ok_near R t y) x) a)
    · exact e.trans (le_add_of_nonneg_right (mul_nonneg a b))

theorem factorSum (w : Pop) (f : Cell → ℝ) (a : ℝ) :
    add w (fun x => f x * a) = add w f * a := by
  simpa only [zero_mul,add_zero,mul_comm a] using lin w f f a 0

/-- Count by a marked vertex. Inside its neighbourhood use the smaller of
    the mass bound and the induction bound in terms of edge weight. -/
theorem ceilingAux {w : Pop} (ok : OK w) (d : ℕ) :
    count R w d ≤ (mass w)^d ∧
    (2 ≤ d → count R w d ≤ Real.sqrt (2*num R w 2)^d) := by
  induction d generalizing w with
  | zero => simp [count]
  | succ d ih =>
    constructor
    · rw [count_step]
      calc
        _ ≤ add w (fun _ => mass w ^ d) := monoAdd ok (fun x _ =>
          (ih (ok_near R ok x)).1.trans (pow_le_pow_left₀
            (mass_nn R (ok_near R ok x)) (massSub R ok x) _))
        _ = _ := by
          simpa only [one_mul, pow_succ', mass] using
            factorSum w (fun _ => 1) (mass w ^ d)
    · intro hd
      by_cases h : d = 1
      · subst d
        rw [count_two,Real.sq_sqrt (mul_nonneg (by norm_num) (num_pos R ok _))]
      let b := Real.sqrt (2*num R w 2)
      have bp : 0 ≤ b := Real.sqrt_nonneg _
      have b2 : b^2 = 2*num R w 2 :=
        Real.sq_sqrt (mul_nonneg (by norm_num) (num_pos R ok _))
      have bd (x : Cell) : count R (near R w x) d ≤ mass (near R w x) * b^(d-1) := by
        have u := ih (ok_near R ok x)
        have g := mass_nn R (ok_near R ok x)
        have pw (t : ℝ) : t^d = t*t^(d-1) := by
          rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
        rcases le_total (mass (near R w x)) b with lo|hi
        · exact u.1.trans (by rw [pw]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g lo _) g)
        · have e : count R (near R w x) d ≤ b^d :=
            (u.2 (by omega)).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (near_edges R ok x) (by norm_num))) _)
          exact e.trans (by rw [pw]; exact mul_le_mul_of_nonneg_right hi (by positivity))
      have e : add w (fun x => mass (near R w x)) = 2*num R w 2 := by
        simpa [num_one, one_add_one_eq_two] using starOne R w 1
      rw [count_step]
      refine (monoAdd ok (fun x _ => bd x)).trans ?_
      change add w (fun x => mass (near R w x)*b^(d-1)) ≤ b^(d+1)
      rw [factorSum,e,← b2,← pow_add,show 2+(d-1)=d+1 by omega]

/-- At fixed order the deficit is at most a constant times the edge deficit. -/
theorem deficit {w : Pop} (ok : OK w) (m : mass w = 1) (d : ℕ) :
    1 - (d:ℝ)^2*(1-2*num R w 2) ≤ count R w d := by
  have nn := (strictMass R ok).1
  rw [m,one_pow] at nn
  let a := 1 - 2*num R w 2
  have ap : 0 ≤ a := sub_nonneg.mpr nn
  induction d with
  | zero => simp [count]
  | succ d ih =>
    have hi := (ceilingAux R ok d).1
    rw [m, one_pow] at hi
    have step : (1-(d:ℝ)*a)*count R w d ≤ count R w (d+1) := by
      by_cases l : (d:ℝ)*a ≤ 1
      · have f := ratio R ok ap d (by rwa [m]) (by rw [m];unfold a;ring)
        rw [m] at f
        unfold count
        rw [Nat.factorial_succ]; push_cast
        convert mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) d.factorial) using 1 <;> ring
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (mul_nonneg (Nat.cast_nonneg _) (num_pos R ok _)))
          (mul_nonneg (Nat.cast_nonneg _) (num_pos R ok _))
    change 1-(↑(d+1:ℕ):ℝ)^2*a ≤ _
    change 1-(d:ℝ)^2*a ≤ _ at ih
    rw [Nat.cast_succ]
    nlinarith only [ih,step,ap,mul_nonneg (Nat.cast_nonneg d) ap,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) ap) (sub_nonneg.mpr hi)]

end GP.Profiles
end

/- PClones -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace GP.Profiles
open GP.Affine GP.Affine.Boundary Set Filter Topology

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def cells (t : List ℕ) : Pop := t.map (fun v => (v,1))
variable (R : Relation)

/-- The labels of distinct vertices may coincide. -/
def realize {n : ℕ} (f : Fin n → ℕ) : Graph n where
  Adj i j := R.edge (f i) (f j) = true
  symm := by intro i j h; rwa [R.sym]
  loopless := by intro i; simp [R.irr]

open scoped Classical

theorem realize_count {n : ℕ} (f : Fin n → ℕ) (r : ℕ) :
    num R (cells ((List.finRange n).map f)) r =
      (((realize R f).cliqueFinset r).card : ℝ) := by
  let G := realize R f
  let w := List.finRange n
  have hw : w.Nodup := List.nodup_finRange n
  have full : w.toFinset = Finset.univ := by ext; simp [w]
  let g := fun i => (f i,(1:ℝ))
  have eq {S : List (Fin n)} (hs : S.Nodup) :
      wt R (S.map g) = indicator G S.toFinset := by
    have equ : (S.map g).Pairwise (fun p q => R.edge p.1 q.1 = true) ↔
        G.IsClique (S.toFinset : Set (Fin n)) := by
      rw [List.pairwise_map,SimpleGraph.isClique_iff,
        List.pairwise_iff_coe_toFinset_pairwise hs G.symm]
      rfl
    have one : ((S.map g).map Prod.snd).prod = 1 := by
      simp [g, List.map_map, Function.comp_def]
    unfold wt Boundary.indicator
    simp only [one, equ]
  have z : cells (w.map f) = w.map g := by rw [cells,List.map_map];rfl
  change num R (cells (w.map f)) r = ((G.cliqueFinset r).card : ℝ)
  rw [z,num_eq_sum,choose_map,List.map_map,← sum_indicator]
  have hh := List.sum_toFinset (indicator G) (subsets_nodup hw r)
  rw [subsets hw, full, List.map_map] at hh
  rw [hh]
  congr 1
  apply List.map_congr_left
  intro S hs
  exact eq ((List.mem_sublistsLen.mp hs).1.nodup hw)

theorem realize_list (t : List ℕ) (n : ℕ) (h : t.length = n) :
    ∃ G : Graph n, ∀ r, num R (cells t) r = ((G.cliqueFinset r).card : ℝ) := by
  subst n
  refine ⟨realize R t.get,fun r => ?_⟩
  simpa only [List.finRange_map_get] using realize_count R t.get r

/-- Zero is reserved for isolates, all old labels are shifted up by one. -/
def padded : Relation where
  edge i j := match i,j with
    | i+1,j+1 => R.edge i j
    | _,_ => false
  sym i j := by cases i <;> cases j <;> simp [R.sym]
  irr i := by cases i <;> simp [R.irr]

def clones (n : ℕ) : Pop → List ℕ
  | [] => []
  | x::w => List.replicate ⌊x.2*(n:ℝ)⌋₊ (x.1+1) ++ clones n w

theorem clones_size (n : ℕ) {w : Pop} (ok : OK w) :
    ((clones n w).length:ℝ) ≤ mass w * n := by
  induction w with
  | nil => simp [clones]
  | cons x w ih =>
    rw [clones,List.length_append,List.length_replicate,Nat.cast_add,mass_cons,add_mul]
    exact add_le_add (Nat.floor_le (mul_nonneg (ok x (by simp)) (by positivity))) (ih (ok_tail ok))

theorem copies_near (p : Cell) (v : Pop) (i m : ℕ) :
    near R (List.replicate m (i,(1:ℝ)) ++ v) p =
      if R.edge p.1 i then List.replicate m (i,(1:ℝ)) ++ near R v p else near R v p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append]
    unfold near at *
    rw [List.filter_cons,ih]
    split <;> simp_all [List.replicate_succ]

theorem near_clones (n : ℕ) (x : Cell) (w : Pop) :
    near (padded R) (cells (clones n w)) (x.1+1,1) =
      cells (clones n (near R w x)) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    rw [clones, cells,List.map_append,List.map_replicate,copies_near]
    unfold cells at ih
    rw [ih]
    unfold near
    rw [List.filter_cons]
    cases e : R.edge x.1 y.1 <;> simp [padded,e,clones,cells]

theorem copies_count (v : Pop) (i m d : ℕ) :
    num R (List.replicate m (i,(1:ℝ)) ++ v) (d+1) =
      num R v (d+1) + (m:ℝ)*num R (near R v (i,1)) d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,num_step,ih,copies_near]
    simp only [R.irr, Bool.false_eq_true, if_false, Nat.cast_succ]
    ring

theorem clones_step (n : ℕ) (x : Cell) (w : Pop) (d : ℕ) :
    num (padded R) (cells (clones n (x::w))) (d+1) =
      num (padded R) (cells (clones n w)) (d+1) +
      (⌊x.2*(n:ℝ)⌋₊:ℝ)*num (padded R) (cells (clones n (near R w x))) d := by
  rw [clones,cells,List.map_append,List.map_replicate,copies_count]
  exact congrArg (fun y => num (padded R) (cells (clones n w)) (d+1) +
    (⌊x.2*(n:ℝ)⌋₊:ℝ)*num (padded R) y d) (near_clones R n x w)

theorem clones_limit {w : Pop} (ok : OK w) (r : ℕ) :
    Tendsto (fun n : ℕ => num (padded R) (cells (clones n w)) r / (n:ℝ)^r)
      atTop (𝓝 (num R w r)) := by
  induction r generalizing w with
  | zero => simp
  | succ d ih =>
    induction w with
    | nil => simp [cells,clones]
    | cons x w hw =>
      have u : Tendsto (fun n : ℕ => (⌊x.2*(n:ℝ)⌋₊:ℝ) / n) atTop (𝓝 x.2) :=
        (tendsto_nat_floor_mul_div_atTop (ok x (by simp))).comp tendsto_natCast_atTop_atTop
      rw [num_step]
      have h := (hw (ok_tail ok)).add (u.mul (ih (ok_near R (ok_tail ok) x)))
      apply h.congr'
      filter_upwards with n
      simp only [clones_step,add_div,div_mul_div_comm,pow_succ' (n:ℝ) d]

theorem padded_graph {w : Pop} (ok : OK w) (m : mass w ≤ 1) (n : ℕ) :
    ∃ G : Graph n, ∀ d : ℕ, 2 ≤ d →
      ((G.cliqueFinset d).card : ℝ) = num (padded R) (cells (clones n w)) d := by
  have l : (clones n w).length ≤ n := by
    exact_mod_cast (clones_size n ok).trans (mul_le_of_le_one_left (by positivity) m)
  let t := List.replicate (n-(clones n w).length) 0 ++ clones n w
  have ht : t.length = n := by simp [t,Nat.sub_add_cancel l]
  obtain ⟨G,hG⟩ := realize_list (padded R) t n ht
  refine ⟨G,fun d hd => ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2 r,← hG]
  unfold t cells
  rw [List.map_append,List.map_replicate,copies_count]
  have e (v : Pop) : near (padded R) v (0,1) = [] := by
    induction v with
    | nil => rfl
    | cons y v ih => unfold near at *; rw [List.filter_cons];simp [padded,ih]
  rw [e,num_nil,mul_zero,add_zero]

end GP.Profiles
end

/- PProfiles -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace GP.Profiles
open GP.Affine GP.Affine.Boundary Set Filter Topology

open scoped Classical

variable (R : Relation)
def dilate (a : ℝ) (w : Pop) : Pop := w.map fun x => (x.1,a*x.2)

theorem dilate_ok {a : ℝ} (ha : 0 ≤ a) {w : Pop} (ok : OK w) : OK (dilate a w) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact mul_nonneg ha (ok x hx)

theorem dilate_mass (a : ℝ) (w : Pop) : mass (dilate a w) = a * mass w := by
  induction w with
  | nil => simp [dilate]
  | cons x w ih =>
    change mass ((x.1,a*x.2)::dilate a w) = _
    rw [mass_cons,mass_cons,ih,mul_add]

theorem near_dilate (a : ℝ) (w : Pop) (p : Cell) :
    near R (dilate a w) (p.1,a*p.2) = dilate a (near R w p) := by
  simp only [near,dilate,List.filter_map,Function.comp_def]

theorem num_dilate (a : ℝ) (w : Pop) (d : ℕ) :
    num R (dilate a w) d = a^d * num R w d := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    induction w with
    | nil => simp [dilate]
    | cons x w hw =>
      change num R ((x.1,a*x.2)::dilate a w) (d+1) = _
      rw [num_step,num_step,near_dilate,hw,ih,pow_succ]
      dsimp only
      ring

/-- Injective clique counts in the n^r normalization. -/
def freq {n : ℕ} (G : Graph n) (r : ℕ) :=
  (r.factorial : ℝ) * ((G.cliqueFinset r).card : ℝ) / (n:ℝ)^r

def profile (k : ℕ) {n : ℕ} (G : Graph n) : ℝ × ℝ :=
  (freq G 2, freq G (k+2))

def limits (k : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ G : (n : ℕ) → Graph n, Tendsto (fun n => profile k (G n)) atTop (𝓝 p)}

theorem finite_model {n : ℕ} (hn : 0 < n) (G : Graph n) :
    ∃ (S : Relation) (w : Pop), OK w ∧ mass w = 1 ∧ ∀ d, freq G d = count S w d := by
  let a := (n:ℝ)⁻¹
  refine ⟨graphRel G, dilate a (vertices (Fin n)),dilate_ok (by unfold a;positivity) vertices_ok,?_,?_⟩
  · rw [dilate_mass,vertices_mass,Fintype.card_fin]
    exact inv_mul_cancel₀ (by positivity)
  intro d
  rw [count,num_dilate,num_cliqueFinset]
  simp only [freq,a,inv_pow,div_eq_mul_inv]
  ring

theorem clone_profiles (k : ℕ) {w : Pop} (ok : OK w) (m : mass w ≤ 1) :
    (count R w 2,count R w (k+2)) ∈ limits k := by
  choose G h using padded_graph R ok m
  have t (r : ℕ) (hr : 2 ≤ r) :
      Tendsto (fun n => freq (G n) r) atTop (𝓝 (count R w r)) := by
    have e := (clones_limit R ok r).const_mul (r.factorial:ℝ)
    apply e.congr'
    filter_upwards with n
    rw [freq,h n r hr,mul_div_assoc]
  exact ⟨G,(t 2 le_rfl).prod_mk_nhds (t (k+2) (by omega))⟩

theorem limits_closed (k : ℕ) : IsClosed (limits k) := by
  apply isClosed_of_closure_subset
  intro p hp
  have best (n : ℕ) : ∃ G : Graph n, ∀ H : Graph n,
      dist (profile k G) p ≤ dist (profile k H) p := by
    obtain ⟨G,_,h⟩ := Finset.exists_min_image (Finset.univ : Finset (Graph n))
      (fun G => dist (profile k G) p) Finset.univ_nonempty
    exact ⟨G,fun H => h H (Finset.mem_univ _)⟩
  choose G g using best
  refine ⟨G, Metric.tendsto_nhds.mpr ?_⟩
  intro ε pos
  obtain ⟨q,⟨H,t⟩,hq⟩ := Metric.mem_closure_iff.mp hp (ε/2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp t (ε/2) (by positivity)] with n hn
  apply lt_of_le_of_lt (g n (H n))
  rw [dist_comm p q] at hq
  linarith [dist_triangle (profile k (H n)) q p]

end GP.Profiles
end

/- PContinuous -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace GP.Profiles
open GP.Affine GP.Affine.Boundary Set Filter Topology

/-- The endpoint 1 cannot be represented by a finite loopless graph of mass one. -/
def bottom (k : ℕ) (q : ℝ) : ℝ := if q < 1 then lower k q else 1

theorem bottom_lt (k : ℕ) {q : ℝ} (h : q < 1) : bottom k q = lower k q :=
  if_pos h
@[simp] theorem bottom_one (k : ℕ) : bottom k 1 = 1 := by simp [bottom]
@[simp] theorem upper_one (k : ℕ) : upper k 1 = 1 := by simp [upper]

variable {k : ℕ}

theorem bottom_upper (hk : 1 ≤ k) {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) :
    bottom k q ≤ upper k q := by
  rcases h.2.eq_or_lt with e|l
  · rw [e,bottom_one,upper_one]
  rw [bottom_lt k l]; exact ordered hk ⟨h.1,l⟩

theorem close_one (hk : 1 ≤ k) {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) :
    1-((k:ℝ)+2)^2*(1-q) ≤ bottom k q := by
  rcases h.2.eq_or_lt with e|l
  · simp [e]
  obtain ⟨R,w,g,n,f,hits⟩ := (lower_attained hk ⟨h.1,l⟩).1
  have b := deficit R g n (k+2)
  rw [f,count,hits] at b
  push_cast at b
  rwa [bottom_lt k l]

theorem glue {a b c : ℝ} {f : ℝ → ℝ} (l : a ≤ b) (h : b ≤ c)
    (u : ContinuousOn f (Icc a b)) (v : ContinuousOn f (Icc b c)) :
    ContinuousOn f (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc l h, continuousOn_iff_isClosed]
  intro t ht
  have p := (u.preimage_isClosed_of_isClosed isClosed_Icc ht).union
    (v.preimage_isClosed_of_isClosed isClosed_Icc ht)
  rw [← union_inter_distrib_right] at p
  exact ⟨_,p,by ext; simp [and_comm]⟩

theorem end_lt (n : ℕ) : qEnd n < 1 := sub_lt_self _ (by unfold u; positivity)

theorem initial_cont (hk : 1 ≤ k) (n : ℕ) : ContinuousOn (bottom k) (Icc 0 (qEnd n)) := by
  induction n with
  | zero => rw [endZero,Icc_self]; exact continuousOn_singleton _ _
  | succ j ih =>
    have step : qEnd j ≤ qEnd (j+1) := by
      unfold qEnd u
      apply sub_le_sub_left
      exact one_div_le_one_div_of_le (by positivity) (by push_cast;linarith)
    apply glue (endMem j).1 step ih
    have hc : ContinuousOn (abscissa j) (strip j) :=
      (continuous_iff_continuousAt.mpr (fun x => (abscissaDeriv j x).continuousAt)).continuousOn
    have sub : Icc (qEnd j) (qEnd (j+1)) ⊆ abscissa j '' strip j := by
      unfold strip at hc
      unfold qEnd strip
      rw [← (stripEndpoints j).1,← (stripEndpoints j).2]
      have p : 0 < u j := by unfold u;positivity
      have l : 1/(1+u j) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+u j)).mpr (by linarith)
      exact hc.surjOn_Icc ⟨l,le_rfl⟩ ⟨le_rfl,l⟩
    exact ((lower_continuous hk j).mono sub).congr
      (fun _ hx => bottom_lt _ (lt_of_le_of_lt hx.2 (end_lt _)))

theorem end_tends : Tendsto qEnd atTop (𝓝 1) := by
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [qEnd] using (tendsto_const_nhds (x := (1:ℝ))).sub hu

theorem upper_cont (k : ℕ) : Continuous (upper k) := by unfold upper;fun_prop

theorem bottom_cont (hk : 1 ≤ k) : ContinuousOn (bottom k) (Icc 0 1) := by
  intro q hq
  rcases hq.2.eq_or_lt with e|l
  · subst q
    rw [ContinuousWithinAt,bottom_one]
    have a : Continuous (fun x : ℝ => 1-((k:ℝ)+2)^2*(1-x)) := by fun_prop
    have b : Tendsto (fun x : ℝ => 1-((k:ℝ)+2)^2*(1-x)) (𝓝[Icc 0 1] 1) (𝓝 1) := by
      simpa using a.continuousWithinAt (x := 1) (s := Icc 0 1) |>.tendsto
    have c := (upper_cont k).continuousWithinAt (x := 1) (s := Icc 0 1) |>.tendsto
    rw [upper_one] at c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' b c
      (eventually_mem_nhdsWithin.mono (fun _ h => close_one hk h))
      (eventually_mem_nhdsWithin.mono (fun _ h => bottom_upper hk h))
  obtain ⟨n,hn⟩ := (end_tends.eventually (Ioi_mem_nhds l)).exists
  apply (initial_cont hk n q ⟨hq.1,le_of_lt hn⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)]
    with x hx h
  exact ⟨hx.1,le_of_lt h⟩

def band (k : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0:ℝ) 1 ∧ bottom k p.1 ≤ p.2 ∧ p.2 ≤ upper k p.1}

theorem band_closed (hk : 1 ≤ k) : IsClosed (band k) := by
  let s : Set (ℝ × ℝ) := Prod.fst ⁻¹' Icc (0:ℝ) 1
  have cs : IsClosed s := isClosed_Icc.preimage continuous_fst
  have lo : ContinuousOn (fun p : ℝ × ℝ => (bottom k p.1, p.2)) s :=
    ((bottom_cont hk).comp continuous_fst.continuousOn (fun _ h => h)).prod
      continuous_snd.continuousOn
  have a := lo.preimage_isClosed_of_isClosed cs isClosed_le_prod
  have b := isClosed_le continuous_snd ((upper_cont k).comp continuous_fst)
  have ee : band k = (s ∩ {p | bottom k p.1 ≤ p.2}) ∩ {p | p.2 ≤ upper k p.1} := by
    ext; exact and_assoc.symm
  rw [ee]; exact a.inter b

end GP.Profiles
end

/- PMain -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace GP.Profiles
open GP.Affine GP.Affine.Boundary Set Filter Topology

variable {k : ℕ}

theorem finite_inside (hk : 1 ≤ k) {n : ℕ} (hn : 0 < n) (G : Graph n) :
    profile k G ∈ band k := by
  obtain ⟨R,w,g,m,c⟩ := finite_model hn G
  have q : 2*num R w 2 ∈ Ico (0:ℝ) 1 := by
    refine ⟨mul_nonneg (by norm_num) (num_pos R g _),?_⟩
    simpa [m] using (strictMass R g).2 (by rw [m]; norm_num)
  change freq G 2 ∈ Icc (0:ℝ) 1 ∧ bottom k (freq G 2) ≤ freq G (k+2) ∧
    freq G (k+2) ≤ upper k (freq G 2)
  rw [c,c,count_two,bottom_lt k q.2]
  exact ⟨⟨q.1,q.2.le⟩,(lower_attained hk q).2 ⟨R,w,g,m,rfl,rfl⟩,
    (ceilingAux R g _).2 (by omega)⟩

theorem limits_inside (hk : 1 ≤ k) : limits k ⊆ band k := by
  rintro p ⟨G,hG⟩
  apply (band_closed hk).mem_of_tendsto hG
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact finite_inside hk hn (G n)

/-- Dilating a weighted minimizer by a factor a, with isolates filling the remainder. -/
theorem ray_lt (hk : 1 ≤ k) {z a : ℝ} (hz : z ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    (a^2*z,a^(k+2)*bottom k z) ∈ limits k := by
  obtain ⟨R,w,g,n,e,h⟩ := (lower_attained hk hz).1
  have m : mass (dilate a w) ≤ 1 := by rw [dilate_mass,n,mul_one];exact ha.2
  have u := clone_profiles R k (dilate_ok ha.1 g) m
  rw [count_two,count,num_dilate,num_dilate,mul_left_comm (2:ℝ),e,
    mul_left_comm ((k+2).factorial:ℝ),h] at u
  rwa [bottom_lt k hz.2]

theorem ray (hk : 1 ≤ k) {z a : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    (a^2*z,a^(k+2)*bottom k z) ∈ limits k := by
  rcases hz.2.eq_or_lt with e|l
  · subst z
    have t := (bottom_cont hk 1 ⟨zero_le_one,le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨end_tends,Eventually.of_forall endMem⟩)
    apply (limits_closed k).mem_of_tendsto
      ((end_tends.const_mul (a^2)).prod_mk_nhds (t.const_mul (a^(k+2))))
    exact Eventually.of_forall (fun n => ray_lt hk ⟨(endMem n).1,end_lt n⟩ ha)
  exact ray_lt hk ⟨hz.1,l⟩ ha

/-- At fixed q run z from q to 1, adding isolates to keep the edge density unchanged. -/
theorem vertical (hk : 1 ≤ k) {q y : ℝ} (pos : 0 < q) (h : q ≤ 1)
    (lo : bottom k q ≤ y) (hi : y ≤ upper k q) : (q,y) ∈ limits k := by
  let f := fun z : ℝ => Real.sqrt (q/z) ^ (k+2) * bottom k z
  have cf : ContinuousOn f (Icc q 1) := by
    have d : ContinuousOn (fun z : ℝ => q/z) (Icc q 1) :=
      continuousOn_const.div continuousOn_id (fun _ hz => (pos.trans_le hz.1).ne')
    exact (d.sqrt.pow _).mul ((bottom_cont hk).mono (Icc_subset_Icc_left pos.le))
  have fl : f q = bottom k q := by simp [f,div_self pos.ne']
  have fr : f 1 = upper k q := by simp [f,upper]
  obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc h cf (show y ∈ Icc (f q) (f 1) by
    rw [fl,fr]; exact ⟨lo,hi⟩)
  have p := pos.trans_le hz.1
  have a : Real.sqrt (q/z) ∈ Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_iff₀ p).mpr (by simpa using hz.1))⟩
  have u := ray hk ⟨p.le,hz.2⟩ a
  rw [Real.sq_sqrt (div_nonneg pos.le p.le),div_mul_cancel₀ _ p.ne'] at u
  exact u

theorem profiles_eq (hk : 1 ≤ k) : limits k = band k := by
  refine Set.Subset.antisymm (limits_inside hk) ?_
  rintro ⟨q,y⟩ ⟨⟨l,h⟩,lo,hi⟩
  change 0 ≤ q at l
  rcases l.eq_or_lt with e|p
  · subst q
    have b : bottom k 0 = 0 := by
      have u := bottom_upper hk (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      simp [bottom,upper] at u ⊢
      exact le_antisymm u (lower_nonneg k 0)
    change bottom k 0 ≤ y at lo
    change y ≤ upper k 0 at hi
    rw [b] at lo
    simp [upper] at hi
    have ey := le_antisymm hi lo
    subst y
    simpa [b] using ray hk (z := 0) (a := 1) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  exact vertical hk p h lo hi

end GP.Profiles
end

/- PStandard -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace GP.Profiles
open GP.Affine GP.Affine.Boundary Set Filter Topology

open scoped Classical

/-- Conventional density, with value zero when n < r. -/
def densityOf {n : ℕ} (G : Graph n) (r : ℕ) :=
  ((G.cliqueFinset r).card : ℝ) / (n.choose r : ℝ)

def usual (k : ℕ) {n : ℕ} (G : Graph n) : ℝ × ℝ :=
  (densityOf G 2, densityOf G (k+2))

def correction (r n : ℕ) := (n.descFactorial r : ℝ) / (n:ℝ)^r

theorem correction_tends (r : ℕ) : Tendsto (correction r) atTop (𝓝 1) := by
  induction r with
  | zero => unfold correction; simp
  | succ r ih =>
    have t := ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ))).mul ih
    rw [sub_zero,one_mul] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop r] with n hn
    simp only [correction,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn.le,
      pow_succ' (n:ℝ) r]
    have p : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [← div_self p,← sub_div,div_mul_div_comm]

theorem normalized {n : ℕ} (G : Graph n) {r : ℕ} (h : r ≤ n) :
    freq G r = densityOf G r * correction r n := by
  have p : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  simp only [freq,densityOf,correction,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [← mul_div_assoc,div_mul_eq_mul_div, mul_comm (r.factorial:ℝ),← mul_assoc,
    mul_div_cancel_right₀ _ p]

theorem usual_equiv {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (G : (i : ℕ) → Graph (n i)) (r : ℕ) (x : ℝ) :
    Tendsto (fun i => densityOf (G i) r) atTop (𝓝 x) ↔
      Tendsto (fun i => freq (G i) r) atTop (𝓝 x) := by
  have c := (correction_tends r).comp hn
  constructor
  · intro h
    have e := h.mul c
    rw [mul_one] at e
    apply e.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop r)] with i hi
    exact (normalized (G i) hi).symm
  · intro h
    have e := h.div c one_ne_zero
    rw [div_one] at e
    apply e.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop r),
      c.eventually_ne one_ne_zero] with i hi hne
    exact (congrArg (fun z => z / correction r (n i)) (normalized (G i) hi)).trans
      (mul_div_cancel_right₀ _ hne)

theorem standard_iff (k : ℕ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (G : (i : ℕ) → Graph (n i)) (p : ℝ × ℝ) :
    Tendsto (fun i => usual k (G i)) atTop (𝓝 p) ↔
      Tendsto (fun i => profile k (G i)) atTop (𝓝 p) := by
  constructor
  · intro h
    exact ((usual_equiv hn G 2 p.1).mp h.fst_nhds).prod_mk_nhds
      ((usual_equiv hn G (k+2) p.2).mp h.snd_nhds)
  · intro h
    exact ((usual_equiv hn G 2 p.1).mpr h.fst_nhds).prod_mk_nhds
      ((usual_equiv hn G (k+2) p.2).mpr h.snd_nhds)

/-- A graph for every order n. -/
def everyOrder (k : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ G : (n : ℕ) → Graph n, Tendsto (fun n => usual k (G n)) atTop (𝓝 p)}

/-- Orders may grow at an arbitrary rate. -/
def feasible (k : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ (n : ℕ → ℕ) (G : (i : ℕ) → Graph (n i)),
    Tendsto n atTop atTop ∧ Tendsto (fun i => usual k (G i)) atTop (𝓝 p)}

theorem all_orders (k : ℕ) : everyOrder k = limits k := by
  ext p
  exact exists_congr (fun G => standard_iff k (n := fun i => i) tendsto_id G p)

theorem feasible_eq {k : ℕ} (hk : 1 ≤ k) : feasible k = band k := by
  apply Set.Subset.antisymm
  · rintro p ⟨n,G,hn,h⟩
    apply (band_closed hk).mem_of_tendsto ((standard_iff k hn G p).mp h)
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact finite_inside hk hi (G i)
  · rw [← profiles_eq hk,← all_orders]
    rintro p ⟨G,h⟩
    exact ⟨fun i => i,G,tendsto_id,h⟩

end GP.Profiles
end

/- PClosure -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace GP.Profiles
open GP.Affine GP.Affine.Boundary Set Filter Topology

variable {k : ℕ}

/- Strengthen Boundary.ordered on the interior by retaining its last strict inequality. -/
theorem strict_gap {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    lower k q < upper k q := by
  obtain ⟨j,x,hx,rfl⟩ := stripCover hq.1.le hq.2
  let t := (1+u j)*x - 1
  have p : 0 < 1+u j := by unfold u; positivity
  have px : 0 < x := lt_of_lt_of_le (by positivity : 0 < 1/(1+u j)) hx.1
  have ht : t ≤ 1 := by
    have uj : u j ≤ 1 := sub_nonneg.mp (endMem j).1
    unfold t
    linarith [mul_le_of_le_one_right p.le hx.2]
  have F : abscissa j x = x*(1 + -t) := by unfold t; rw [abscissaEq]; ring
  have b : ((k:ℝ)+2) - ((k:ℝ)+1)*(1+u j)*x ≤ (1 + -t)^(k+1) := by
    have e := one_add_mul_le_pow (by linarith : -2 ≤ -t) (k+1)
    push_cast at e
    unfold t at *
    linarith
  have hq1 : Real.sqrt (abscissa j x) < 1 :=
    by nlinarith [Real.sq_sqrt hq.1.le, hq.2]
  rw [lower_curve hk hx, normalizedCurve, upper]
  calc
    _ ≤ prodP k (u j)*x^(k+1)*(1 + -t)^(k+1) :=
      mul_le_mul_of_nonneg_left b (mul_nonneg (prod_unit k j).1 (by positivity))
    _ = prodP k (u j)*(abscissa j x)^(k+1) := by rw [F,mul_pow,mul_assoc]
    _ ≤ (abscissa j x)^(k+1) :=
      mul_le_of_le_one_left (pow_nonneg hq.1.le _) (prod_unit k j).2
    _ = Real.sqrt (abscissa j x)^(2*(k+1)) := by rw [pow_mul, Real.sq_sqrt hq.1.le]
    _ < _ := pow_lt_pow_right_of_lt_one₀ (Real.sqrt_pos.mpr hq.1) hq1 (by omega)


theorem slice_closure (hk : 1 ≤ k) {q y : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Icc (bottom k q) (upper k q)) : (q,y) ∈ closure (region k) := by
  rw [bottom_lt k hq.2,← closure_Ioo (strict_gap hk hq).ne] at hy
  have c : Continuous (fun t : ℝ => (q,t)) := by fun_prop
  exact c.continuousWithinAt.mem_closure hy
    (fun _ ht => ⟨⟨hq.1.le,hq.2⟩,ht⟩)

theorem low_closure (hk : 1 ≤ k) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    (q,bottom k q) ∈ closure (region k) := by
  have c : ContinuousOn (fun t => (t,bottom k t)) (Icc 0 1) :=
    continuousOn_id.prod (bottom_cont hk)
  have hc := (c q hq).mono Ioo_subset_Icc_self
  have mem : q ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  rw [← closure_closure]
  exact hc.mem_closure mem (fun t ht =>
    slice_closure hk ht ⟨le_rfl,bottom_upper hk ⟨ht.1.le,ht.2.le⟩⟩)

theorem band_is_closure (hk : 1 ≤ k) : band k = closure (region k) := by
  apply Set.Subset.antisymm
  · rintro ⟨q,y⟩ h
    change q ∈ Icc (0:ℝ) 1 ∧ bottom k q ≤ y ∧ y ≤ upper k q at h
    rcases h with ⟨hq,lo,hi⟩
    by_cases inner : q ∈ Ioo (0:ℝ) 1
    · exact slice_closure hk inner ⟨lo,hi⟩
    have e : upper k q ≤ bottom k q := by
      rcases hq.1.eq_or_lt with z|p
      · subst q
        simpa [upper,bottom] using lower_nonneg k 0
      · rcases hq.2.eq_or_lt with o|l
        · rw [o,upper_one,bottom_one]
        exact (inner ⟨p,l⟩).elim
    rw [le_antisymm (hi.trans e) lo]
    exact low_closure hk hq
  · apply closure_minimal _ (band_closed hk)
    rintro ⟨q,y⟩ h
    change q ∈ Ico (0:ℝ) 1 ∧ y ∈ Ioo (lower k q) (upper k q) at h
    exact ⟨⟨h.1.1,h.1.2.le⟩, (bottom_lt k h.1.2).le.trans h.2.1.le, h.2.2.le⟩

theorem limits_closure (hk : 1 ≤ k) : limits k = closure (region k) :=
  (profiles_eq hk).trans (band_is_closure hk)

open MeasureTheory

/-- A continuous extension is only used to establish measurability of the open slices. -/
theorem region_measurable (hk : 1 ≤ k) : MeasurableSet (region k) := by
  let f := fun q : ℝ => bottom k (min 1 (max 0 q))
  have cf : Continuous f := by
    have c : Continuous (fun q : ℝ => min 1 (max 0 q)) := by fun_prop
    exact (bottom_cont hk).comp_continuous c (fun _ =>
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
  have e : region k = regionBetween f (upper k) (Ico 0 1) := by
    ext p
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro hp
    simp only [f,max_eq_right hp.1,min_eq_right hp.2.le,bottom_lt k hp.2]
  rw [e]
  exact measurableSet_regionBetween cf.measurable (upper_cont k).measurable measurableSet_Ico

theorem band_volume (hk : 1 ≤ k) : volume (band k) = volume (region k) := by
  change (volume : Measure ℝ).prod volume (band k) =
    (volume : Measure ℝ).prod volume (region k)
  rw [Measure.prod_apply (band_closed hk).measurableSet,
    Measure.prod_apply (region_measurable hk)]
  apply lintegral_congr
  intro q
  by_cases h : q ∈ Ico (0:ℝ) 1
  · have h' : q ∈ Icc (0:ℝ) 1 := ⟨h.1,h.2.le⟩
    have e : Prod.mk q ⁻¹' band k = Icc (lower k q) (upper k q) := by
      ext y; simp [band,h'.1,h'.2,bottom_lt k h.2]
    have f : Prod.mk q ⁻¹' region k = Ioo (lower k q) (upper k q) := by
      ext y; simp [region,regionBetween,h.1,h.2]
    rw [e,f,Real.volume_Icc,Real.volume_Ioo]
  have f : Prod.mk q ⁻¹' region k = ∅ := by
    ext y
    simp [region,regionBetween]
    exact fun a b => (h ⟨a,b⟩).elim
  rw [f,measure_empty]
  by_cases g : q ∈ Icc (0:ℝ) 1
  · have a : q = 1 := g.2.eq_or_lt.resolve_right (fun l => h ⟨g.1,l⟩)
    subst q
    have e : Prod.mk (1:ℝ) ⁻¹' band k = Icc (1:ℝ) 1 := by
      ext y
      simp [band];exact ⟨fun h => le_antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩
    rw [e,Icc_self,measure_singleton]
  · have e : Prod.mk q ⁻¹' band k = ∅ := by
      ext y; simp [band]; exact fun a b => (g ⟨a,b⟩).elim
    rw [e,measure_empty]

theorem limit_area (hk : 1 ≤ k) :
    (volume (limits k)).toReal / (2*((k+2).factorial:ℝ)) = volumeZ k := by
  rw [profiles_eq hk,band_volume hk,normalized_area hk]

end GP.Profiles
end

/- PResult -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace GP.Profiles
open GP.Affine GP.Affine.Boundary Set Filter Topology

open scoped Classical
open MeasureTheory

def endsOf {α : Type*} [DecidableEq α] : Sym2 α → Finset α :=
  Sym2.lift ⟨fun a b => {a,b},fun a b => by ext; simp [or_comm]⟩

theorem endsOf_mem {α : Type*} [DecidableEq α] (e : Sym2 α) (x : α) :
    x ∈ endsOf e ↔ x ∈ e := by
  induction e using Sym2.inductionOn with
  | _ a b => simp [endsOf,Sym2.mem_iff]

theorem edges_two {n : ℕ} (G : Graph n) :
    G.edgeFinset.card = (G.cliqueFinset 2).card := by
  have inj : Function.Injective (endsOf (α := Fin n)) := by
    intro e f h
    apply Sym2.ext
    intro x
    rw [← endsOf_mem,← endsOf_mem,h]
  have e : G.edgeFinset.image endsOf = G.cliqueFinset 2 := by
    ext s
    rw [Finset.mem_image,SimpleGraph.mem_cliqueFinset_iff,SimpleGraph.isNClique_iff]
    constructor
    · rintro ⟨e,h,rfl⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        have ha : G.Adj a b := SimpleGraph.mem_edgeFinset.mp h
        change G.IsClique (({a,b} : Finset (Fin n)) : Set (Fin n)) ∧
          ({a,b} : Finset (Fin n)).card = 2
        simp [SimpleGraph.isClique_pair,ha,ha.ne]
    · rintro ⟨h,c⟩
      obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp c
      rw [Finset.coe_insert,Finset.coe_singleton,SimpleGraph.isClique_pair] at h
      exact ⟨s(a,b),SimpleGraph.mem_edgeFinset.mpr (h ab),rfl⟩
  rw [← e,Finset.card_image_of_injective _ inj]

/-- Edge density and unordered d-clique density, in binomial coordinates. -/
def ordinary {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : ℝ × ℝ :=
  ((G.edgeFinset.card:ℝ) / (n.choose 2:ℝ),
    ((G.cliqueFinset d).card:ℝ) / (n.choose d:ℝ))

/-- The order may tend to infinity through any sequence. -/
def profiles (d : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
    Tendsto n atTop atTop ∧ Tendsto (fun i => ordinary d (G i)) atTop (𝓝 p)}

theorem ordinary_eq {n : ℕ} (k : ℕ) (G : Graph n) :
    ordinary (k+2) G = usual k G := by
  rw [ordinary,edges_two];rfl

theorem profiles_band (d : ℕ) (hd : 3 ≤ d) : profiles d = band (d-2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
  rw [Nat.add_comm 2 k,Nat.add_sub_cancel,← feasible_eq (by omega : 1 ≤ k)]
  unfold profiles feasible
  simp_rw [ordinary_eq]

/-- Main identification with both bounding curves and both endpoints. -/
theorem identification (d : ℕ) (hd : 3 ≤ d) :
    profiles d = closure (region (d-2)) :=
  (profiles_band d hd).trans (band_is_closure (by omega : 1 ≤ d-2))

theorem all_sizes (d : ℕ) (hd : 3 ≤ d) :
    profiles d = {p | ∃ G : (n : ℕ) → SimpleGraph (Fin n),
      Tendsto (fun n => ordinary d (G n)) atTop (𝓝 p)} := by
  rw [profiles_band d hd]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
  rw [Nat.add_comm 2 k,Nat.add_sub_cancel,← profiles_eq (by omega : 1 ≤ k),← all_orders]
  unfold everyOrder
  simp_rw [ordinary_eq]

theorem extreme_one (d : ℕ) (hd : 3 ≤ d) (y : ℝ) :
    ((1,y) ∈ profiles d) ↔ y = 1 := by
  rw [profiles_band d hd]
  simp [band]
  exact ⟨fun h => le_antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩

theorem profile_volume (d : ℕ) (hd : 3 ≤ d) :
    volume (profiles d) = volume (region (d-2)) := by
  rw [profiles_band d hd,band_volume (by omega : 1 ≤ d-2)]

theorem profile_area (d : ℕ) (hd : 3 ≤ d) :
    (volume (profiles d)).toReal / (2*(d.factorial:ℝ)) = volumeZ (d-2) := by
  rw [profile_volume d hd]
  have h := normalized_area (by omega : 1 ≤ d-2)
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ d)] at h

theorem profile_zeta (d : ℕ) (hd : 3 ≤ d) :
    (volume (profiles d)).toReal / (2*(d.factorial:ℝ)) =
    ((d:ℝ)-2) / ((d+2).factorial:ℝ) *
      (1+((d:ℝ)-1)*(∑ j ∈ Finset.range (d-1),
          (stir (d-1) (j+1):ℝ) * (riemannZeta ((d-j:ℕ):ℂ)).re)) := by
  rw [profile_area d hd,volumeStirling,Nat.cast_sub (by omega : 2 ≤ d),Nat.cast_ofNat,
    show d-2+4 = d+2 by omega, show d-2+1 = d-1 by omega,
    show d-2+2 = d by omega, show (d:ℝ)-2+1=d-1 by ring]
  rfl

end GP.Profiles
end

namespace GP.Profiles
#print axioms count_step
#print axioms count_two
#print axioms mass_nn
#print axioms near_edges
#print axioms factorSum
#print axioms ceilingAux
#print axioms deficit
#print axioms realize_count
#print axioms realize_list
#print axioms clones_size
#print axioms copies_near
#print axioms near_clones
#print axioms copies_count
#print axioms clones_step
#print axioms clones_limit
#print axioms padded_graph
#print axioms dilate_ok
#print axioms dilate_mass
#print axioms near_dilate
#print axioms num_dilate
#print axioms finite_model
#print axioms clone_profiles
#print axioms limits_closed
#print axioms bottom_lt
#print axioms bottom_one
#print axioms upper_one
#print axioms bottom_upper
#print axioms close_one
#print axioms glue
#print axioms end_lt
#print axioms initial_cont
#print axioms end_tends
#print axioms upper_cont
#print axioms bottom_cont
#print axioms band_closed
#print axioms finite_inside
#print axioms limits_inside
#print axioms ray_lt
#print axioms ray
#print axioms vertical
#print axioms profiles_eq
#print axioms correction_tends
#print axioms normalized
#print axioms usual_equiv
#print axioms standard_iff
#print axioms all_orders
#print axioms feasible_eq
#print axioms strict_gap
#print axioms slice_closure
#print axioms low_closure
#print axioms band_is_closure
#print axioms limits_closure
#print axioms region_measurable
#print axioms band_volume
#print axioms limit_area
#print axioms endsOf_mem
#print axioms edges_two
#print axioms ordinary_eq
#print axioms profiles_band
#print axioms identification
#print axioms all_sizes
#print axioms extreme_one
#print axioms profile_volume
#print axioms profile_area
#print axioms profile_zeta
#check identification
#check profiles_band
#check all_sizes
#check extreme_one
#check profile_volume
#check profile_area
#check profile_zeta
#print ordinary
#print profiles
#print GP.Affine.Boundary.region
#print band
#print bottom
end GP.Profiles
