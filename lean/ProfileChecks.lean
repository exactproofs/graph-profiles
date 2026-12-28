import ProfileRegion

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace GP.Profiles
open GP.Affine GP.Affine.Boundary Set Filter Topology

/- Regression tests for the limiting profiles.
   The four boundary checks are named and audited. We additionally exhibit a finite
   three-vertex witness and distinguish its two normalizations in one statement. -/
open MeasureTheory
open scoped Classical

theorem extreme_zero (d : ℕ) (hd : 3 ≤ d) (y : ℝ) :
    ((0,y) ∈ profiles d) ↔ y = 0 := by
  rw [profiles_band d hd]
  have hk : 1 ≤ d - 2 := by omega
  have b : bottom (d-2) 0 = 0 := by
    have u := bottom_upper hk (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    simp [bottom, upper] at u ⊢
    exact le_antisymm u (lower_nonneg (d-2) 0)
  simp [band,b,upper]
  exact ⟨fun h => le_antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩

/-- At the Turán knot q = 2/3 the lower triangle density is 2/9. -/
theorem triangle_knot : bottom 1 (2/3) = 2/9 := by
  have hx : (2/3:ℝ) ∈ strip 1 := by
    unfold strip u
    constructor <;> norm_num
  have a : abscissa 1 (2/3) = 2/3 := by
    rw [abscissaEq]; unfold u; norm_num
  have c : curve 1 1 (2/3) = 2/9 := by
    rw [normalizedCurve]; unfold u; norm_num [prodP]
  have l := lower_curve (k := 1) (j := 1) (by norm_num) hx
  rw [a,c] at l
  rw [bottom_lt 1 (by norm_num),l]

theorem triangle_forbidden : ((2/3 : ℝ), (0:ℝ)) ∉ profiles 3 := by
  rw [profiles_band 3 (by norm_num)]
  intro h
  have lo : bottom 1 (2/3) ≤ 0 := h.2.1
  rw [triangle_knot] at lo
  norm_num at lo

/-- The witness lies strictly between the curves, even before taking the closure. -/
theorem triangle_inside : ((3/8 : ℝ), (3/32 : ℝ)) ∈ region 1 := by
  have hx : (3/4:ℝ) ∈ strip 0 := by
    unfold strip u
    constructor <;> norm_num
  have a : abscissa 0 (3/4) = 3/8 := by
    rw [abscissaEq]; unfold u; norm_num
  have c : curve 1 0 (3/4) = 0 := by
    rw [normalizedCurve]; unfold u; norm_num [prodP]
  have l := lower_curve (k := 1) (j := 0) (by norm_num) hx
  rw [a,c] at l
  change (3/8:ℝ) ∈ Ico (0:ℝ) 1 ∧ lower 1 (3/8) < 3/32 ∧ (3/32:ℝ) < Real.sqrt (3/8)^3
  rw [l]
  refine ⟨⟨by norm_num,by norm_num⟩,by norm_num,?_⟩
  have h : (1/2:ℝ) ≤ Real.sqrt (3/8) := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
  exact lt_of_lt_of_le (by norm_num : (3/32:ℝ) < (1/2)^3)
    (pow_le_pow_left₀ (by norm_num) h 3)

theorem triangle_realizable : ((3/8 : ℝ), (3/32 : ℝ)) ∈ profiles 3 := by
  rw [identification 3 (by norm_num)]
  exact subset_closure triangle_inside

/-- The path P3 is realized by the labels 0,1,0 and the different-label relation.
    Its finite binomial profile is excluded as a limit. Its power profile is a limit. -/
theorem path_three :
    ∃ G : SimpleGraph (Fin 3), G.edgeFinset.card = 2 ∧ (G.cliqueFinset 3).card = 0 ∧
      ordinary 3 G = (2/3,0) ∧ profile 1 G = (4/9,0) ∧
      ordinary 3 G ∉ profiles 3 ∧ profile 1 G ∈ profiles 3 := by
  obtain ⟨G,h⟩ := realize_list different [0,1,0] 3 rfl
  have e : ((G.cliqueFinset 2).card : ℝ) = 2 := by
    rw [← h]
    norm_num [cells,near,different,List.filter_cons]
  have t : ((G.cliqueFinset 3).card : ℝ) = 0 := by
    rw [← h]
    norm_num [cells,near,different,List.filter_cons]
  have a : ordinary 3 G = (2/3,0) := by
    rw [ordinary,edges_two,e,t]; norm_num [Nat.choose]
  have b : profile 1 G = (4/9,0) := by
    change (freq G 2,freq G 3) = _
    rw [freq,freq,e,t]; norm_num [Nat.factorial]
  refine ⟨G,?_,?_,a,b,?_,?_⟩
  · rw [edges_two];exact_mod_cast e
  · exact_mod_cast t
  · rw [a];exact triangle_forbidden
  · rw [profiles_band 3 (by norm_num)]
    exact finite_inside (by decide : 1 ≤ 1) (by decide : 0 < 3) G

theorem triangle_area :
    (volume (profiles 3)).toReal / 12 = (1 + 2*(Z 2 - Z 3))/120 := by
  have h := profile_area 3 (by norm_num)
  rw [show (3:ℕ)-2 = 1 from rfl, volume3] at h
  rwa [show (2:ℝ) * ((3:ℕ).factorial : ℝ) = 12 by norm_num [Nat.factorial]] at h

#print axioms extreme_zero
#print axioms triangle_knot
#print axioms triangle_forbidden
#print axioms triangle_inside
#print axioms triangle_realizable
#print axioms path_three
#print axioms triangle_area
#check extreme_zero
#check triangle_forbidden
#check triangle_inside
#check triangle_realizable
#check path_three
#check triangle_area

end GP.Profiles
end
