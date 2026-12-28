import NoLog
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


/-- Integer upper roots, characterized without real arithmetic. -/
def Root (n k t : Nat) := 1 ≤ t ∧ (t-1)^k < n ∧ n ≤ t^k

theorem rootExists (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) : ∃ t, Root n k t := by
  have aux (v : Nat) (h : n ≤ v^k) : ∃ t, Root n k t := by
    induction v with
    | zero =>
      cases k with
      | zero => omega
      | succ k => rw [Nat.pow_succ,Nat.mul_zero] at h;omega
    | succ v ih =>
      by_cases good : n ≤ v^k
      · exact ih good
      · exact ⟨v+1,by omega,by rw [Nat.succ_sub_one];omega,h⟩
  apply aux n
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    have h := Nat.mul_le_mul_right n (show 1 ≤ n^k from Nat.pow_pos hn)
    simpa using h

noncomputable def root (n k : Nat) :=
  if h : 1 ≤ n ∧ 1 ≤ k then Classical.choose (rootExists n k h.1 h.2) else 0

theorem rootSpec (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Root n k (root n k) := by
  unfold root
  rw [dif_pos (And.intro hn hk)]
  exact Classical.choose_spec _

theorem rootBounds (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n ≤ root n k ^ k ∧ root n k ^ k ≤ 2^k*n := by
  obtain ⟨h,h',h''⟩ := rootSpec n k hn hk
  refine ⟨h'',?_⟩
  by_cases a : root n k = 1
  · rw [a,Nat.one_pow];exact Nat.mul_pos (Nat.pow_pos (by decide)) hn
  have h0 := Nat.pow_le_pow_left (show root n k ≤ 2*(root n k-1) by omega) k
  rw [Nat.mul_pow] at h0
  exact Nat.le_trans h0 (Nat.mul_le_mul_left _ (Nat.le_of_lt h'))

/-- n^(d+2/3) + n^(d+1-1/(d-1)) in integer upper-root units, d=p+3. -/
noncomputable def rate (p n : Nat) := scale n p (root n 3) (root n (p+2))
def AtMost (f g : Nat → Nat) := ∃ C N, ∀ n : Nat, N ≤ n → f n ≤ C*g n
def Prior (p : Nat) := ∃ C L N, ∀ n : Nat, N ≤ n →
    inputs n p (root n 3) (root n (p+2)) C L

theorem applyRate {n p C L : Nat} (hn : 1 ≤ n) (big : cutoff 1 p ≤ n)
    (base : inputs n p (root n 3) (root n (p+2)) C L) :
    H n (p+3) ≤ constantA C L*rate p n := by
  have r := rootBounds n 3 hn (by decide)
  rw [show root n 3 ^ 3 = root n 3*root n 3*root n 3 by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul],show 2^3=8 by decide] at r
  exact noLog hn (rootSpec n 3 hn (by decide)).1 r.1 r.2 big base

theorem holesRate {p : Nat} (prior : Prior p) :
    AtMost (fun n => H n (p+3)) (rate p) := by
  obtain ⟨C,L,N,base⟩ := prior
  exact ⟨constantA C L,max 1 (max N (cutoff 1 p)),fun n hn =>
    applyRate (by omega) (by omega) (base n (by omega))⟩

def dist (i j : Nat) := (i-j)+(j-i)

/-- If a two-term reference is known for the sum of the hull lengths,
    the same reference works for the number of attainable pairs. -/
theorem pairsRate {p D : Nat} (prior : Prior p) (target correction : Nat → Nat)
    (reference : AtMost (fun n => dist (target n) (D*F n (p+3)+correction n)) (rate p)) :
    AtMost (fun n => dist (target n) (D*M n (p+3)+correction n)) (rate p) := by
  obtain ⟨C,N,h⟩ := holesRate prior
  obtain ⟨C',N',h'⟩ := reference
  refine ⟨C'+D*C,max N N',?_⟩
  intro n hn
  have a := h n (by omega)
  have b := h' n (by omega)
  dsimp only [dist] at b ⊢
  obtain ⟨lo,hi⟩ := second18 (D:=D) (target:=target n) (correction:=correction n)
    (err:=C'*rate p n) a (by omega) (by omega)
  rw [Nat.add_mul,Nat.mul_assoc D C]
  omega

end GP.Digits
