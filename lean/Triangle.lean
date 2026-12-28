import Goodman
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


/-- Rational cuts for the two curves. Each part's natural number is in
    units of 1/k. The tolerance 1/h tends to zero from above.
    The number s of large equal parts is fixed across all approximations. -/
def AboveLower (n E q : Nat) : Prop :=
  ∃ s : Nat, 1 ≤ s ∧ ∀ h : Nat, 1 ≤ h →
    ∃ k a b : Nat, 0<k ∧ b≤a ∧
      let u := List.replicate s a ++ [b]
      total id u=k*n ∧ k*k*E ≤ elem u 2 ∧
      h*elem u 2 ≤ h*(k*k*E)+k*k ∧
      h*(elem u 3+k*k*k*(3*(n*n))) ≤ h*(k*k*k*q)+k*k*k

theorem tol (x y k h : Nat) (hh : 1 ≤ h) (le : h*x ≤ h*y+k) :
    x ≤ y+k := by
  apply cancelPos hh
  have cmp := Nat.mul_le_mul_right k hh
  rw [Nat.one_mul] at cmp
  rw [Nat.mul_add]
  omega

theorem cutGoodman {n E q : Nat} (h : AboveLower n E q) : AboveGoodman n E q := by
  obtain ⟨s,_,approx⟩ := h
  obtain ⟨k,a,b,hk,_,sz,ed,_,cl⟩ := approx (6*n+1) (by omega)
  by_cases dense : n*n ≤ 4*E
  · exact goodScale hk sz ed dense cl
  have qmin : 3*(n*n) ≤ q := by
    by_cases zero : n=0
    · subst n;simp
    apply Classical.byContradiction
    intro neg
    have hq := Nat.mul_le_mul_left (k*k*k) (show q+1 ≤ 3*(n*n) by omega)
    rw [Nat.mul_succ] at hq
    have t := Nat.mul_le_mul_left (6*n+1) hq
    have c := cl
    rw [Nat.mul_add (6*n+1)] at t c
    have hpos : 0<k*k*k := Nat.mul_pos (Nat.mul_pos hk hk) hk
    have h2 := Nat.mul_le_mul_right (k*k*k) (show 2 ≤ 6*n+1 by omega)
    omega
  have tq := Nat.mul_le_mul_left n qmin
  rw [show n*(3*(n*n))=3*(n*n*n) by ac_rfl] at tq
  have ex := Nat.mul_le_mul_left (2*E) (show 2*(2*E) ≤ n*n by omega)
  rw [Nat.mul_left_comm (2*E) 2] at ex
  unfold AboveGoodman;omega

theorem cutSorted (s a b : Nat) (h : b ≤ a) : Sorted (List.replicate s a ++ [b]) := by
  induction s with
  | zero => simp [Sorted]
  | succ s ih =>
    rw [List.replicate_succ,List.cons_append]
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · rw [(List.mem_replicate.mp hx).2];omega
    · simp at hx;omega

theorem denseMax {n k E s a b : Nat} (hn : 96 ≤ n)
    (dense : (n-4)*(n-4)<4*E)
    (hs : 1 ≤ s) (hk : 0<k)
    (sz : total id (List.replicate s a ++ [b])=k*n)
    (ed : k*k*E ≤ elem (List.replicate s a ++ [b]) 2) :
    a ≤ k*(2*n/3+1) := by
  rw [catTotal,repTotal] at sz
  change s*a+(0+b)=k*n at sz
  apply Classical.byContradiction
  intro err
  have huge := Nat.mul_le_mul_left k (show 2*n ≤ 3*(2*n/3+1) by omega)
  rw [Nat.mul_left_comm k 2,Nat.mul_left_comm k 3] at huge
  have pair : s=1 := by
    by_cases p : 2≤s
    · have := Nat.mul_le_mul_right a p;omega
    omega
  subst s
  change k*k*E ≤ elem [b] 2+a*elem [b] 1 at ed
  rw [first,show elem [b] 2=0 by rfl] at ed
  change k*k*E ≤ 0+a*(0+b) at ed
  simp only [Nat.zero_add] at ed
  have ba : 2*b ≤ a := by omega
  have nonneg : 4*(a*b) ≤ a*a+4*(b*b) := by
    have t := squareAM a (2*b)
    rw [show 2*(a*(2*b))=2*2*(a*b) by ac_rfl,
        show 2*b*(2*b)=2*2*(b*b) by ac_rfl] at t
    omega
  have par : 9*(a*b) ≤ 2*((a+b)*(a+b)) := by
    have mul := Nat.mul_le_mul_right a ba
    rw [show 2*b*a=2*(a*b) by ac_rfl] at mul
    rw [squared]
    omega
  have eq : a+b=k*n := by omega
  rw [eq,show k*n*(k*n)=k*k*(n*n) by ac_rfl] at par
  have bd : 9*E ≤ 2*(n*n) := by
    apply cancelPos (Nat.mul_pos hk hk)
    rw [Nat.mul_left_comm (k*k) 9,Nat.mul_left_comm (k*k) 2]
    omega
  have large := Nat.mul_le_mul_right n hn
  have idn : (n-4)*(n-4)+8*n=n*n+16 := by
    have := squared (n-4) 4
    rw [Nat.sub_add_cancel (by omega : 4 ≤ n)] at this
    omega
  omega

theorem cutFraction {n E q : Nat} (hn : 96≤n) (h : AboveLower n E q)
    (dense : (n-4)*(n-4)<4*E) : Fractional n E q (2*n/3+1) := by
  obtain ⟨s,hs,approx⟩ := h
  obtain ⟨k,a,b,hk,hb,sz,ed,ub,c⟩ := approx 1 (by decide)
  have cap := denseMax hn dense hs hk sz ed
  rw [Nat.one_mul,Nat.one_mul] at ub c
  refine ⟨k,_,hk,sz,cutSorted s a b hb,?_,ed,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · rw [(List.mem_replicate.mp hi).2];exact cap
    · simp at hi;omega
  · rw [Nat.mul_succ];exact ub
  · rw [Nat.mul_succ];exact c

/-- B1 for all orders and all integral edge and triangle targets,
    expressed with rational cuts. No graph existence premise. -/
theorem triangleInterval (n E q : Nat) (hn : 1 ≤ n) (he : E ≤ B n 2)
    (lower : AboveLower n E q) (upper : BelowUpper n E q) : Row n E 3 q := by
  have g := cutGoodman lower
  have large := (densityWidth n E q hn he g upper).1
  exact triangleB n E q hn he g upper (cutFraction large lower)

end GP.Digits
