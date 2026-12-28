import DCurve

noncomputable section
namespace GP.All
open GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {i : ℕ} {n a b : ℝ} (k : ℕ)
theorem side (hn : 0<n) (i : ℕ) : 0<stop n i ∧ stop n i < n := by
  have := up i
  unfold stop
  exact ⟨by positivity, (div_lt_iff₀ (by linarith : 0<1+u i)).mpr (by nlinarith)⟩
theorem turn (l : stop n i ≤ a) : n≤(1+u i)*a := by
  have := up i
  rw [mul_comm];exact (div_le_iff₀ (by linarith : 0<1+u i)).mp l
theorem rev (l : stop n i ≤ a) (ab : a < b) : edge n i b < edge n i a := by
  have := up i
  have w : 0 < (b-a)*((1+u i)*(a+b)-2*n) :=
    mul_pos (by linarith) (by nlinarith [turn l])
  unfold edge;linarith
theorem sBounds (ha : 0 ≤ a) (ab : a ≤ b) :
    0 ≤ slope k i a ∧ slope k i a ≤ slope k i b ∧ slope k i b ≤ K k*pw k b := by
  obtain ⟨p,q⟩ := ampRange k i
  have hb := ha.trans ab
  have kp := Kp k
  unfold slope pw
  refine ⟨by positivity,by gcongr,?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left kp.le q) (by positivity)
theorem rise {f v : ℝ → ℝ} (ab : a≤b) (h : ∀ t, HasDerivAt f (v t) t)
    (pos : ∀ t, a≤t → t≤b → 0 ≤ v t) : f a ≤ f b := by
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (f':=v) (convex_Icc a b)
    (show ContinuousOn f _ from fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).hasDerivWithinAt)
    (fun t ht => pos t (interior_subset ht).1 (interior_subset ht).2)
  exact m (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab
theorem stepG (hn : 0<n) (l : stop n i≤a) (ab : a≤b) :
    slope k i a*(edge n i a-edge n i b) ≤ g k n i a-g k n i b ∧
    g k n i a-g k n i b ≤ slope k i b*(edge n i a-edge n i b) := by
  have p := (side hn i).1.le.trans l
  constructor
  · have h := rise ab (fun t => ((dEdge n i t).const_mul (slope k i a)).sub (dg k n i t))
      (by intro t ha _; nlinarith only [mul_nonneg (sub_nonneg.mpr (sBounds (i:=i) k p ha).2.1) (sub_nonneg.mpr (turn (l.trans ha)))])
    linarith only [h]
  have h := rise ab (fun t => (dg k n i t).sub ((dEdge n i t).const_mul (slope k i b)))
    (by intro t ha hb;nlinarith only [mul_nonneg (sub_nonneg.mpr (sBounds (i:=i) k (p.trans ha) hb).2.1) (sub_nonneg.mpr (turn (l.trans ha)))])
  linarith only [h]
theorem revG (hn : 0<n) (l : stop n i≤a) (ab : a≤b) : g k n i b ≤ g k n i a := by
  rcases ab.eq_or_lt with rfl|lt
  · exact le_rfl
  have t := (sBounds (i:=i) k ((side hn i).1.le.trans l) ab).1
  linarith only [(stepG k hn l ab).1,mul_nonneg t (sub_nonneg.mpr (rev l lt).le)]
theorem stepJ (hn : 0<n) (l : stop n i≤a) (ab : a≤b) :
    g k n i b*(edge n i a-edge n i b) ≤ J k n i b-J k n i a ∧
    J k n i b-J k n i a ≤ g k n i a*(edge n i a-edge n i b) := by
  constructor
  · have h := rise ab (fun t => (dJ k n i t).add ((dEdge n i t).const_mul (g k n i b)))
      (by intro t ha hb;nlinarith only [mul_nonneg (sub_nonneg.mpr (revG k hn (l.trans ha) hb)) (sub_nonneg.mpr (turn (l.trans ha)))])
    linarith only [h]
  have h := rise ab (fun t => ((dEdge n i t).const_mul (-g k n i a)).sub (dJ k n i t))
    (by intro t ha _;nlinarith only [mul_nonneg (sub_nonneg.mpr (revG k hn l ha)) (sub_nonneg.mpr (turn (l.trans ha)))])
  linarith only [h]


def knot (k : ℕ) (n : ℝ) (i : ℕ) :=
  (∑ j ∈ Finset.range i, piece k j)/2*n^(d k+2)
def area (k : ℕ) (n : ℝ) (i : ℕ) (t : ℝ) := knot k n i+J k n i n-J k n i t

theorem u_next (i : ℕ) : u (i+1)=u i/(1+u i) := by
  unfold u;push_cast
  have := Nat.cast_nonneg (α:=ℝ) i
  field_simp
theorem firstE (n : ℝ) (i : ℕ) : edge n i n=start n i := by unfold edge start;ring
theorem lastE (n : ℝ) (i : ℕ) : edge n i (stop n i)=start n (i+1) := by
  unfold edge start stop
  have := up i
  rw [u_next];field_simp;ring

theorem lastG (k : ℕ) (n : ℝ) (i : ℕ) :
    g k n i (stop n i)=g k n (i+1) n := by
  have p := up i
  have eq := shiftP k (by linarith : 0<1+u i)
  rw [←u_next,prodP] at eq
  have h : n/(1+u i)=n*(1/(1+u i)) := by ring
  unfold g stop
  rw [h,pow_succ _ (k+1),mul_pow, pow_succ n (k+1)]
  have l : n*(1/(1+u i))*(1+u i)=n := by field_simp
  linear_combination -n^(k+1)*n*eq - (prodP k (u i)*((k:ℝ)+1)*n^(k+1)*(1/(1+u i))^(k+1))*l

theorem firstA (k : ℕ) (n : ℝ) (i : ℕ) :
    area k n i n=knot k n i := by simp [area]
theorem primitive (k i : ℕ) (n a : ℝ) :
    J k n i (n*a)=prodP k (u i)*antider k (1+u i) a*n^(d k+2) := by
  unfold J antider d
  simp only [mul_pow]
  ring
theorem delta (k : ℕ) (n : ℝ) (i : ℕ) :
    J k n i n-J k n i (stop n i) =piece k i/2*n^(d k+2) := by
  have t := primitive k i n 1
  rw [mul_one] at t
  rw [stop,show n/(1+u i)=n*(1/(1+u i)) by ring,t,primitive,piece,integralOK]
  ring
theorem lastA (k : ℕ) (n : ℝ) (i : ℕ) :
    area k n i (stop n i)=area k n (i+1) n := by
  rw [firstA,area,add_sub_assoc,delta]
  unfold knot;rw [Finset.sum_range_succ];ring
end GP.All
