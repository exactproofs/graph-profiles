import Bridge
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


theorem logTiny {n h : Nat} (hn : 1 ≤ n) (pow : 2^h ≤ n) :
    h+1 ≤ 3*root n 3 := by
  have simple (k : Nat) : k+1 ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ];omega
  have bound : (2^(h/3))^3 ≤ (root n 3)^3 := by
    rw [← Nat.pow_mul]
    apply Nat.le_trans _ (Nat.le_trans pow (rootSpec n 3 hn (by decide)).2.2)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := orderRoot (by decide) bound
  have := simple (h/3)
  omega

/-- v j is a natural approximation to j times the volume coefficient.
    Its intended value is floor (j*v_d). The implication is uniform in v. -/
def mainTerm (p : Nat) (v : Nat → Nat) (n : Nat) :=
  v (2*fac (p+3)*n^(p+5))

def scaled (p : Nat) (x n : Nat) := 2*fac (p+3)*x+(p+1)*n^(p+4)

/-- Proposition 14, (26), with a binary logarithm and integer units. -/
def Formula26 (p : Nat) (v : Nat → Nat) : Prop :=
  ∃ C N, ∀ n : Nat, N ≤ n → ∃ h : Nat, 2^h ≤ n ∧ n < 2^(h+1) ∧
    dist (mainTerm p v n) (scaled p (F n (p+3)) n) ≤ C*n^(p+3)*(h+1)

theorem reduce26 {p : Nat} {v : Nat → Nat} (formula : Formula26 p v) :
    AtMost (fun n => dist (mainTerm p v n) (scaled p (F n (p+3)) n)) (rate p) := by
  obtain ⟨C,N,h⟩ := formula
  refine ⟨C*3,max 1 N,fun n hn => ?_⟩
  obtain ⟨i,pow,_,le⟩ := h n (by omega)
  have a := logTiny (by omega) pow
  have z := Nat.mul_le_mul_left (root n 3) (rootSpec n 3 (by omega) (by decide)).1
  rw [Nat.mul_one] at z
  have b : i+1 ≤ 3*(root n 3*root n 3+root n (p+2)^(p+1)) := by omega
  apply Nat.le_trans le
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  unfold rate scale
  apply Nat.le_of_eq
  ac_rfl

theorem twoTermsFromRows {p : Nat} {v : Nat → Nat} (rowEst : RowInputs p)
    (formula : Formula26 p v) :
    AtMost (fun n => dist (mainTerm p v n) (scaled p (M n (p+3)) n)) (rate p) :=
  pairsRate (D:=2*fac (p+3)) (fromRowInputs rowEst) (mainTerm p v)
    (fun n => (p+1)*n^(p+4)) (reduce26 formula)


/-- For d = 3 or 4, a single n^d ceil(cuberoot n)^2 suffices. -/
noncomputable def smallRate (p n : Nat) := n^(p+3)*(root n 3*root n 3)

theorem lowOrders {p : Nat} {f : Nat → Nat} (hp : p ≤ 1) (a : AtMost f (rate p)) :
    AtMost f (smallRate p) := by
  obtain ⟨C,N,h⟩ := a
  refine ⟨C*2,max N 1,fun n hn => ?_⟩
  let U := root n 3
  have b : Root n 3 U := rootSpec n 3 (by omega) (by decide)
  have t : root n (p+2)^(p+1) ≤ U*U := by
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
    · change root n 2 ^ 1 ≤ _
      rw [Nat.pow_one]
      have r := rootSpec n 2 (by omega) (by decide)
      have cap : n ≤ (U*U)^2 := by
        apply Nat.le_trans b.2.2
        rw [Nat.pow_succ U 2,Nat.pow_two,Nat.pow_two]
        exact Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left U b.1)
      have := orderPower (Nat.lt_of_lt_of_le r.2.1 cap)
      omega
    · exact Nat.le_of_eq (Nat.pow_two U)
  apply Nat.le_trans (h n (by omega))
  unfold rate scale smallRate
  rw [Nat.mul_assoc C 2,Nat.mul_left_comm 2 (n^(p+3))]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold U at *;omega))

theorem A34 {p : Nat} {v : Nat → Nat} (hp : p ≤ 1) (rowEst : RowInputs p)
    (formula : Formula26 p v) :
    AtMost (fun n => H n (p+3)) (smallRate p) ∧
    AtMost (fun n => dist (mainTerm p v n) (scaled p (M n (p+3)) n)) (smallRate p) :=
  ⟨lowOrders hp (missingFromRows rowEst),lowOrders hp (twoTermsFromRows rowEst formula)⟩

end GP.Digits
