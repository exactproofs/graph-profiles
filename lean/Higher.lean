import Budget
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


theorem orderPower {a b k : Nat} (h : a^k < b^k) : a < b := by
  apply Classical.byContradiction
  intro hn
  exact Nat.not_lt_of_le (Nat.pow_le_pow_left (show b ≤ a by omega) k) h

theorem orderRoot {a b k : Nat} (hk : 0<k) (h : a^k ≤ b^k) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have hb : b < a := by omega
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ,Nat.pow_succ] at h
    have hh := Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (n:=k) (show 0<a by omega))
    exact Nat.not_lt_of_le h (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.le_of_lt hb) k)) hh)

theorem powerCut (n i : Nat) :
    ∃ k : Nat, (2^k)^(i+3) ≤ 2*n+1 ∧ 2*n+1 < (2^(k+1))^(i+3) := by
  have grow (v : Nat) : v < 2^v := by
    induction v with
    | zero => decide
    | succ v ih => rw [Nat.pow_succ]; omega
  have find (v : Nat) (hv : 2*n+1 < (2^v)^(i+3)) :
      ∃ k : Nat, (2^k)^(i+3) ≤ 2*n+1 ∧ 2*n+1 < (2^(k+1))^(i+3) := by
    induction v with
    | zero => simp at hv
    | succ v ih =>
      by_cases h : (2^v)^(i+3) ≤ 2*n+1
      · exact ⟨v,h,hv⟩
      · exact ih (by omega)
  apply find (2*n+1)
  have hg := grow (2*n+1)
  rw [Nat.pow_succ]
  apply Nat.lt_of_lt_of_le hg
  have h := Nat.mul_le_mul_right (2^(2*n+1)) (show 1 ≤ (2^(2*n+1))^(i+2)
    from Nat.pow_pos (Nat.pow_pos (by decide)))
  simpa only [Nat.one_mul] using h

noncomputable def levels (n i : Nat) := Classical.choose (powerCut n i)+1

def factor (i : Nat) := 2+2*((2^(i+3)-1)*(i+3))
def floorN (i : Nat) := (2*(3*factor i^(i+2)))^(i+3)

def cutoff : Nat → Nat → Nat
 | _, 0 => 1
 | i, l+1 => max (floorN i) (cutoff (i+1) l)

theorem down (n i len : Nat) (b : Nat → Nat) (hb : ∀ j, 1 ≤ j → b j ≤ n)
    (hi : 1 ≤ i) (big : cutoff i len ≤ n) :
    Fits (levels n) b n i len ∧ (reserve (levels n) i len)^(i+2) ≤ n := by
  induction len generalizing i with
  | zero => simp [Fits,reserve]
  | succ len ih =>
    rw [cutoff] at big
    obtain ⟨prev,small⟩ := ih (i+1) (by omega) (by omega)
    rw [show i+1+2=i+3 by omega] at small
    let V := reserve (levels n) (i+1) len
    let k := Classical.choose (powerCut n i)
    let w := 2^k
    have lo : w^(i+3) ≤ 2*n+1 := (Classical.choose_spec (powerCut n i)).1
    have high : 2*n+1 < (2^(levels n i))^(i+3) := (Classical.choose_spec (powerCut n i)).2
    have he : 2^(levels n i) = w*2 := Nat.pow_succ 2 k
    have hV : V < 2^(levels n i) := orderPower (Nat.lt_of_le_of_lt small (by omega))
    constructor
    · rw [Fits]
      have := hb i hi
      exact ⟨by omega,Nat.le_trans (Examples.bPow _ _) small,prev⟩
    · have hsize : reserve (levels n) i (len+1) ≤ factor i*w := by
        rw [reserve,cost,he]
        let C := (2^(i+3)-1)*(i+3)
        have hmul := Nat.mul_le_mul_left C (Nat.sub_le (w*2) 1)
        change V+C*(w*2-1) ≤ (2+2*C)*w
        rw [Nat.add_mul,show 2*C*w=C*(w*2) by ac_rfl]
        rw [he] at hV
        omega
      apply Nat.le_trans (Nat.pow_le_pow_left hsize _)
      rw [Nat.mul_pow]
      have need : 2*(3*factor i^(i+2)) < w*2 := by
        rw [← he]
        apply orderPower (k:=i+3)
        have base : floorN i ≤ n := by omega
        exact Nat.lt_of_le_of_lt base (by omega)
      have strong : 3*factor i^(i+2) ≤ w := by omega
      have hh := Nat.mul_le_mul_right (w^(i+2)) strong
      rw [Nat.mul_assoc, Nat.mul_comm w] at hh
      rw [Nat.pow_succ] at lo
      omega


/-- The box of A2 without an assumed dyadic schedule, chosen graph,
    triangle cutoff, or budget for the higher orders. -/
theorem uniformInner (n p r e U L : Nat) (b : Nat → Nat)
    (hu : 1 ≤ U) (hn : n ≤ U*U*U) (hr : r ≤ n)
    (hb : ∀ i, 1 ≤ i → b i ≤ n)
    (hq : n+b 0 ≤ L*n*n)
    (big : cutoff 1 p ≤ n)
    (low : 16*((1+9*L+2)*(U*U)*(U*U)) ≤ e)
    (gap : 4*e+8*((1+9*L+2)*(U*U)*(U*U)) ≤ r*r) :
    Inner r e p n b := by
  obtain ⟨fits,pow⟩ := down n 1 p b hb (by decide) big
  have v : reserve (levels n) 1 p ≤ 1*U := by
    rw [Nat.one_mul]
    apply orderRoot (k:=3) (by decide)
    apply Nat.le_trans pow
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hn
  have q : n+b 0 ≤ L*(U*U)*(U*U)*(U*U) := by
    apply Nat.le_trans hq
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left L hn) hn)
    apply Nat.le_of_eq
    ac_rfl
  obtain ⟨s,l,fit⟩ := budget r e _ _ U 1 L hu (Nat.le_trans hr hn) v q low gap
  exact innerA fits (Nat.le_trans (Examples.bPow _ _) pow) fit

/-- All integral targets up to L n² for triangles and from n to 2n
    for larger orders. The conclusion constructs actual finite graphs. -/
theorem allTargets (n p r e U L : Nat)
    (hu : 1 ≤ U) (hn : n ≤ U*U*U) (hr : r ≤ n)
    (big : cutoff 1 p ≤ n)
    (low : 16*((1+9*L+2)*(U*U)*(U*U)) ≤ e)
    (gap : 4*e+8*((1+9*L+2)*(U*U)*(U*U)) ≤ r*r)
    (target : Nat → Nat)
    (htr : n ≤ target 3 ∧ target 3 ≤ L*n*n)
    (hhi : ∀ j, 4 ≤ j → j ≤ p+3 → n ≤ target j ∧ target j ≤ 2*n) :
    ∃ G : Graph, G.size = r ∧ c G.rel G.w 2 = e ∧
       ∀ j, 3 ≤ j → j ≤ p+3 → c G.rel G.w j = target j := by
  let b := fun i : Nat => if i=0 then L*n*n-n else n
  let D := fun i : Nat => target (i+3)-n
  have tuple := uniformInner n p r e U L b hu hn hr
    (by intro i hi; simp [b,show i≠0 by omega])
    (by simp [b];omega) big low gap
  have ok (i : Nat) (hi : i ≤ p) : D i ≤ b i := by
    by_cases h : i=0
    · subst i; simp [b,D];omega
    · have h' := hhi (i+3) (by omega) (by omega)
      simp [D,b,h]; omega
  obtain ⟨G,sz,ed,ct⟩ := tuple D ok
  refine ⟨G,sz,ed,?_⟩
  intro j hj hp
  have eq := ct (j-3) (by omega)
  unfold D at eq
  rw [Nat.sub_add_cancel hj] at eq
  have t : n ≤ target j := by
    by_cases h : j=3
    · rw [h];exact htr.1
    exact (hhi j (by omega) hp).1
  exact eq.trans (Nat.add_sub_of_le t)

end GP.Digits
