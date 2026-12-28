import GraphCounts

/- The exact top gap uses the same Rows.H as the asymptotic bounds. -/
-- High degree

/- Extension of (24), including the penultimate row. -/
namespace GP.Gaps
open Rows
set_option maxHeartbeats 1500000

def firstGap (k r : Nat) := B (r-1) (k-1)

def altGap (k a r : Nat) :=
  if r+1 = a then firstGap k r
  else B (a-2) (k-1) - B (if r+2 = a then r-1 else r) (k-1)

def delta (k a r : Nat) := min (firstGap k r) (altGap k a r)

theorem oneMissing {u : Word} {f : Nat → Bool}
    (len : (u.filter f).length+1 = u.length) :
    ∃ z, f z = false ∧ u.Perm (z::u.filter f) := by
  induction u with
  | nil => simp at len
  | cons x u ih =>
    rw [List.filter_cons,List.length_cons] at len
    rw [List.filter_cons]
    cases e : f x with
    | false =>
      simp only [e,Bool.false_eq_true,if_false] at len ⊢
      have eq : u.filter f = u := (List.filter_sublist _).eq_of_length (by omega)
      exact ⟨x,e,by rw [eq]⟩
    | true =>
      simp only [e,if_true,List.length_cons] at len ⊢
      obtain ⟨z,hz,hp⟩ := ih (by omega)
      exact ⟨z,hz,(hp.cons x).trans (List.Perm.swap _ _ _)⟩

variable (R : Relation)
theorem removeLeast (w : Word) (p : 0 < w.length) :
    ∃ (x : Nat) (v : Word), w.Perm (x::v) ∧
     w.length * deg R v x ≤ 2*c R w 2 ∧
     ∀ y ∈ v, deg R v x ≤ deg R (x::v) y := by
  obtain ⟨x,hx,hmin⟩ := least w (deg R w) p
  let v := w.erase x
  have P : w.Perm (x::v) := List.perm_cons_erase hx
  have e (y : Nat) : deg R w y = deg R (x::v) y := (P.filter _).length_eq
  have ex := (e x).trans (degHead R x v)
  refine ⟨x,v,P,?_,?_⟩
  · rw [← ex, ← hand]
    exact totalLower w _ _ hmin
  · intro y hy
    rw [← e y, ← ex]
    exact hmin y (P.mem_iff.mpr (List.mem_cons_of_mem _ hy))

theorem loseAtMostOne (x y : Nat) (u : Word) : deg R (x::u) y ≤ deg R u y + 1 := by
  unfold deg
  rw [List.filter_cons]
  split <;> simp

theorem predPascal {j a : Nat} (ha : 0 < a) (hj : 0 < j) :
    B a j = B (a-1) j + B (a-1) (j-1) := by
  simpa only [Nat.sub_add_cancel ha,Nat.sub_add_cancel hj] using pascal (a-1) (j-1)

theorem denseSize {a r m : Nat} (ra : r+2 ≤ a) (lo : a ≤ m)
    (bound : (m+1)*(a-1) ≤ 2*(B a 2 + r)) : m = a := by
  have ha := tri a
  by_cases h : a < m
  · have e := Nat.mul_le_mul_right (a-1) (show a+2 ≤ m+1 by omega)
    have id : (a+2)*(a-1) + (a+2) = a*a + 2*a := by
      rw [← Nat.mul_succ, show (a-1).succ=a by omega, Nat.add_mul]
    omega
  · omega

/-- At minimum degree a-1 only one other vertex is missed.
    Both endpoints of this nonedge have degree a-1. The induced
    neighborhood has exactly B(a-2,2)+r-1 edges. -/
theorem high {a k r x : Nat} {u : Word} (pk : 2 ≤ k) (kr : k ≤ r)
    (ra : r+2 ≤ a) (size : u.length = a)
    (degX : deg R u x = a-1)
    (minimum : ∀ y ∈ u, deg R u x ≤ deg R (x::u) y)
    (ev : c R u 2 + deg R u x = B a 2 + r) :
    c R u (k+1) + c R (u.filter (R.edge x)) k +
        (B (a-2) (k-1) - B (r-1) (k-1)) ≤ B a (k+1) + B r k := by
  let N := u.filter (R.edge x)
  have lengthN : N.length = a-1 := degX
  obtain ⟨z,hz,p⟩ := oneMissing (show N.length+1 = u.length by omega)
  have hmin := minimum z (p.mem_iff.mpr (by simp))
  rw [degX] at hmin
  unfold deg at hmin
  rw [List.filter_cons,R.sym z x,hz] at hmin
  simp only [Bool.false_eq_true,if_false] at hmin
  have eq : (u.filter (R.edge z)).length = a-1 := by
    have e : (u.filter (R.edge z)).length = (N.filter (R.edge z)).length := by
      rw [(p.filter (R.edge z)).length_eq,List.filter_cons,R.irr]
      rfl
    have le := List.length_filter_le (R.edge z) N
    omega
  have split : c R u 2 = c R N 2 + (a-1) := by
    have ed : (N.filter (R.edge z)).length = a-1 := by
      rw [(p.filter (R.edge z)).length_eq,List.filter_cons,R.irr] at eq
      exact eq
    rw [perm R p,edgeCons,ed]
  have aa := eStep (a:=a) (by omega)
  have ab : B (a-1) 2 = B (a-2) 2 + (a-2) := eStep (a:=a-1) (by omega)
  have rest := colex R k (by omega) u (a-1) r (by omega) (by omega)
  have sub : c R N k ≤ B (a-2) k + B (r-1) (k-1) := by
    have work := colex R (k-1) (by omega) N (a-2) (r-1) (by omega) (by omega)
    rw [show k-1+1=k by omega] at work
    exact work
  have bump : B (a-1) k = B (a-2) k + B (a-2) (k-1) :=
    predPascal (by omega) (by omega)
  have le := mono (show r-1 ≤ a-2 by omega) (k-1)
  change c R u (k+1) + c R N k + _ ≤ _
  rw [bStep (show 0<a by omega)]
  omega
end GP.Gaps

-- Extended gap
namespace GP.Gaps
open Rows
set_option maxHeartbeats 3000000
variable (R : Relation)

/-- Every value except the colex maximum loses at least delta.
    The missing case t=a-1 is handled by the neighborhood bound high. -/
theorem extendedGap {k a r : Nat} (pk : 2 ≤ k) (kr : k ≤ r) (ra : r < a)
    (w : Word) (e : c R w 2 = B a 2 + r) :
    c R w (k+1) = B a (k+1) + B r k ∨ c R w (k+1) + delta k a r ≤ B a (k+1) + B r k := by
  suffices all : ∀ n : Nat, ∀ v : Word, v.length = n → c R v 2 = B a 2 + r →
      c R v (k+1) = B a (k+1) + B r k ∨ c R v (k+1) + delta k a r ≤ B a (k+1) + B r k from
    all _ _ rfl e
  intro n
  induction n with
  | zero =>
    intro v h ev
    rw [List.length_eq_zero.mp h, cnil] at ev
    omega
  | succ n ih =>
    intro v len ev
    have hl := (orderMin R (by omega) ev).2 (by omega)
    obtain ⟨x,u,hp,hdg,hlive⟩ := removeLeast R v (by omega)
    have lu := hp.length_eq
    rw [List.length_cons] at lu
    let t := deg R u x
    have ht : t < a := minBound ra (by omega) (by intro;omega) (ev ▸ hdg)
    have boundMin : (u.length+1)*t ≤ 2*(B a 2 + r) := by
      rw [← lu,← ev]
      exact hdg
    rw [perm R hp, edgeCons] at ev
    change c R u 2 + t = _ at ev
    rw [perm R hp, cons]
    have bound : c R (u.filter (R.edge x)) k ≤ B t k := cap R _ _
    have kp : 0 < k := by omega
    by_cases zero : t = 0
    · have h := ih u (by omega) (by omega)
      rw [zero, small kp] at bound
      omega
    have d1 : delta k a r ≤ B (r-1) (k-1) := Nat.min_le_left _ _
    have splitR := predPascal (a:=r) (j:=k) (by omega) (by omega)
    by_cases lt : t < r
    · right
      have rest := colex R k kp u a (r-t) (by omega) (by omega)
      have cv := convex (l:=1) (u:=t) (v:=r-t) (h:=r-1) kp (by omega) (by omega) (by omega)
      rw [small (show 1 < k by omega)] at cv
      omega
    have j := mono (show r-1 ≤ a-2 by omega) (k-1)
    by_cases eq : t = r
    · have triangularRow : c R u 2 = B a 2 := by omega
      by_cases size : u.length = a
      · left
        have work := full R u (by rw [size, triangularRow])
        have exactU := work (fun _ => true) (k+1)
        have trivialFilter : u.filter (fun _ => true) = u := List.filter_eq_self.mpr (by simp)
        rw [trivialFilter, size] at exactU
        have exactT : c R (u.filter (R.edge x)) k = B t k := work _ _
        rw [exactU, exactT, eq]
      · right
        have live : ∀ y ∈ u, 0 < deg R u y := by
          intro y hy
          have h : t ≤ deg R u y + 1 := Nat.le_trans (hlive y hy) (loseAtMostOne R x y u)
          omega
        have tg := triGap R k pk u a (by omega) (by omega) triangularRow live
        rw [eq] at bound
        omega
    · right
      have r2 : r+2 ≤ a := by omega
      have alt : delta k a r ≤ B (a-2) (k-1) - B (if r+2 = a then r-1 else r) (k-1) := by
        have h : delta k a r ≤ altGap k a r := Nat.min_le_right _ _
        rwa [altGap,if_neg (show r+1 ≠ a by omega)] at h
      by_cases last : t=a-1
      · rw [last] at boundMin
        have size := denseSize r2 (by omega) boundMin
        have h := high R pk kr r2 size (show deg R u x = a-1 from last) hlive ev
        have comp := mono (show r-1 ≤ (if r+2=a then r-1 else r) by split <;> omega) (k-1)
        omega
      rw [if_neg (show r+2 ≠ a by omega)] at alt
      have incr := mono (show r ≤ a-2 by omega) (k-1)
      have step := eStep (show 0 < a by omega)
      have rest := colex R k kp u (a-1) (a-1+r-t) (by omega) (by omega)
      have cv := convex (l:=r+1) (u:=t) (v:=a-1+r-t) (h:=a-2) kp (by omega) (by omega) (by omega)
      have f : B (r+1) k = B r k + B r (k-1) := by
        simpa only [show k-1+1=k by omega] using pascal r (k-1)
      have g : B (a-1) k = B (a-2) k + B (a-2) (k-1) := by
        simpa only [show a-2+1=a-1 by omega, show k-1+1=k by omega] using pascal (a-2) (k-1)
      rw [bStep (show 0 < a by omega)]
      omega

end GP.Gaps

-- Twins
namespace GP.Gaps
open Rows
set_option maxHeartbeats 2000000

/-- K_{m+3} with two disjoint edges removed and optional isolates.
    The two last active vertices have the same neighborhood. -/
def twins (m i : Nat) :=
  if i < m then m else if i=m then m-1 else if i ≤ m+2 then m+1 else 0

theorem twinCount {m n j : Nat} (hn : m+3 ≤ n) (jp : 0 < j) :
    c (edges (twins m)) (desc n) (j+1) =
      B m (j+1) + B (m-1) j + 2 * (B m j + B (m-1) (j-1)) := by
  let R := edges (twins m)
  have fullC (i k : Nat) (h : i ≤ m) : c R (desc i) k = B i k := by
    apply complete
    intro x hx
    simp [twins,show x < m by omega,show x ≤ m by omega]
  have atN (k : Nat) : c R (desc (m+1)) (k+1) = B m (k+1) + B (m-1) k := by
    have e : twins m m = m-1 := by simp [twins]
    unfold R at *
    rw [addNext,e,Nat.min_eq_right (by omega : m-1 ≤ m),fullC m _ (by omega),fullC (m-1) _ (by omega)]
  change c R _ _ = _
  induction hn with
  | refl =>
    have e : twins m (m+1) = m+1 := by unfold twins; split <;> first | omega | split <;> first | omega | split <;> omega
    have f : twins m (m+2) = m+1 := by unfold twins; split <;> first | omega | split <;> first | omega | split <;> omega
    have a := atN (j-1)
    rw [show j-1+1=j by omega] at a
    unfold R at *
    rw [addNext, addNext (twins m) (m+1) j,e,f,Nat.min_eq_right (show m+1 ≤ m+2 by omega),
        Nat.min_self,atN,a]
    omega
  | @step i hn ih =>
    change m+3 ≤ i at hn
    have e : twins m i = 0 := by
      simp [twins, show ¬ i < m by omega,show i ≠ m by omega, show ¬ i ≤ m+2 by omega]
    unfold R at *
    rw [addNext,e,Nat.min_eq_right (Nat.zero_le _),ih,fullC 0 _ (by omega),small jp,Nat.add_zero]

theorem twoRemoved {r n k : Nat} (hn : r+3 ≤ n) (pk : 2 ≤ k) (kr : k ≤ r) :
    ∃ q, Row n (B (r+2) 2 + r) (k+1) q ∧
      q + (B r (k-1) - B (r-1) (k-1)) = B (r+2) (k+1) + B r k := by
  let R := edges (twins r)
  refine ⟨c R (desc n) (k+1),⟨⟨R,desc n⟩,descLen _,?_,rfl⟩,?_⟩
  · change c R (desc n) 2 = _
    unfold R
    have g := twinCount hn (show 0<1 by omega)
    rw [b1,b1,show 1-1=0 by rfl,b0,show 1+1=2 by rfl] at g
    rw [pas2,pas2]
    omega
  · unfold R
    rw [twinCount hn (show 0<k by omega),pascal (r+1) k,pascal r k]
    have b : B (r+1) k = B r k + B r (k-1) := by
      simpa only [show k-1+1=k by omega] using pascal r (k-1)
    have h := predPascal (a:=r) (j:=k) (by omega) (by omega)
    have le := mono (show r-1 ≤ r by omega) (k-1)
    omega
end GP.Gaps

-- Full runner
namespace GP.Gaps
open Rows
set_option maxHeartbeats 1500000

theorem positive {k r a : Nat} (pk : 2 ≤ k) (kr : k ≤ r) (ra : r < a) :
    0 < delta k a r := by
  have pos : 0 < firstGap k r := by
    have s := mono (show k-1 ≤ r-1 by omega) (k-1)
    rw [diag] at s
    exact s
  have alt : 0 < altGap k a r := by
    unfold altGap
    split
    · exact pos
    · next ne =>
      let m := if r+2=a then r-1 else r
      have m1 : k-2 ≤ m := by unfold m;split <;> omega
      have m2 : m+1 ≤ a-2 := by unfold m;split <;> omega
      have h := mono m1 (k-2)
      rw [diag] at h
      have y := mono m2 (k-1)
      have rec : B (m+1) (k-1) = B m (k-1) + B m (k-2) := by
        simpa only [show k-2+1=k-1 by omega] using pascal m (k-2)
      change 0 < B (a-2) (k-1) - B m (k-1)
      omega
  unfold delta
  omega

theorem firstReal {k r a n : Nat} (pk : 2 ≤ k) (kr : k ≤ r) (ra : r < a)
    (hn : a+2 ≤ n) :
    ∃ q, Row n (B a 2+r) (k+1) q ∧ q + firstGap k r = B a (k+1) + B r k := by
  have h := realize (show r-1 ≤ a by omega) (show 1 ≤ a by omega) hn pk
  rw [small (show 1<k by omega),Nat.add_zero (B a (k+1)+B (r-1) k),show B a 2+(r-1)+1=B a 2+r by omega] at h
  refine ⟨_,h,?_⟩
  unfold firstGap
  rw [predPascal (a:=r) (j:=k) (by omega) (by omega),Nat.add_assoc]

/-- On the bulk rows use a clique of order a-1 and two independent
    extra vertices of degrees a-2 and r+1. -/
theorem otherReal {k r a n : Nat} (pk : 2 ≤ k) (kr : k ≤ r) (ra : r < a)
    (hn : a+2 ≤ n) :
    ∃ q, Row n (B a 2+r) (k+1) q ∧ q + altGap k a r = B a (k+1) + B r k := by
  unfold altGap
  by_cases end1 : r+1=a
  · rw [if_pos end1]
    exact firstReal pk kr ra hn
  rw [if_neg end1]
  by_cases end2 : r+2=a
  · rw [if_pos end2,← end2,show r+2-2=r by omega]
    exact twoRemoved (by omega) pk kr
  rw [if_neg end2]
  have h := realize (show a-2 ≤ a-1 by omega) (show r+1 ≤ a-1 by omega)
    (show a-1+2 ≤ n by omega) pk
  have ea := eStep (a:=a) (by omega)
  rw [show B (a-1) 2+(a-2)+(r+1)=B a 2+r by omega] at h
  refine ⟨_,h,?_⟩
  have g : B (a-1) k = B (a-2) k + B (a-2) (k-1) :=
    predPascal (by omega) (by omega)
  have f : B (r+1) k = B r k + B r (k-1) := by
    simpa only [show k-1+1=k by omega] using pascal r (k-1)
  have le := mono (show r ≤ a-2 by omega) (k-1)
  rw [bStep (show 0<a by omega)]
  omega

/-- All partial rows with k ≤ r < a, with no restriction 2r ≤ a-2. -/
theorem fullRunner {k r a n : Nat} (pk : 2 ≤ k) (kr : k ≤ r) (ra : r < a)
    (hn : a+2 ≤ n) :
    let U := B a (k+1)+B r k
    let g := delta k a r
    0 < g ∧ g ≤ U ∧ Row n (B a 2 + r) (k+1) U ∧
    Row n (B a 2 + r) (k+1) (U-g) ∧
    ∀ q, Row n (B a 2 + r) (k+1) q → q = U ∨ q+g ≤ U := by
  dsimp only
  have witness : ∃ q, Row n (B a 2+r) (k+1) q ∧ q + delta k a r = B a (k+1) + B r k := by
    unfold delta
    by_cases h : firstGap k r ≤ altGap k a r
    · rw [Nat.min_eq_left h]; exact firstReal pk kr ra hn
    · rw [Nat.min_eq_right (by omega)]; exact otherReal pk kr ra hn
  obtain ⟨q,hq,hw⟩ := witness
  refine ⟨positive pk kr ra,by omega,?_,?_,?_⟩
  · have h := realize (show r ≤ a by omega) (show 0 ≤ a by omega) hn pk
    simpa only [small (show 0<k by omega),Nat.add_zero] using h
  · rwa [show B a (k+1)+B r k-delta k a r=q by omega]
  · rintro y ⟨G,_,e,e'⟩
    rw [← e']
    exact extendedGap G.rel pk kr ra G.w e

theorem example32 {n : Nat} (hn : 10 ≤ n) :
    Row n 32 3 62 ∧ Row n 32 3 60 ∧ ¬ Row n 32 3 61 := by
  obtain ⟨_,_,u,v,h⟩ := fullRunner (k:=2) (r:=4) (a:=8) (by decide) (by decide) (by decide) hn
  refine ⟨u,v,fun t => ?_⟩
  have x : 61=62 ∨ 61+2≤62 := h 61 t
  omega
end GP.Gaps

-- Double
namespace GP.Gaps
open Rows
set_option maxHeartbeats 1500000

theorem rowLower {n k a r : Nat} (pk : 2 ≤ k) (kr : k ≤ r)
    (ra : r < a) (hn : a+2 ≤ n) :
    delta k a r - 1 ≤ holes n (k+1) (B a 2 + r) := by
  let U := B a (k+1) + B r k
  let g := delta k a r
  let F := fun q => flag (Missing n (k+1) (B a 2 + r) q)
  obtain ⟨pg,gu,up,lo,cut⟩ := fullRunner pk kr ra hn
  have capU : U ≤ B n (k+1) := rowCap up
  change 0 < g at pg
  change g ≤ U at gu
  have span : ∀ i, i < g-1 → 1 ≤ F (U-g+1+i) := by
    intro i hi
    apply Nat.le_of_eq
    symm
    apply yes
    refine ⟨fun h => ?_,U-g,U,lo,up,by omega,by omega⟩
    have := cut _ h
    change U-g+1+i = U ∨ U-g+1+i+g ≤ U at this
    omega
  have block := sumLe (f:=fun _ => 1) (g:=fun i => F (U-g+1+i)) (g-1) span
  rw [sumConst, Nat.mul_one] at block
  have full := sumMono F (show U-g+1+(g-1) ≤ B n (k+1)+1 by omega)
  rw [sumSpan] at full
  change g-1 ≤ sum F (B n (k+1)+1)
  omega


def contribution (k a r : Nat) := if k ≤ r then delta k a r - 1 else 0
def blockSum (k a : Nat) := sum (contribution k a) a

/-- All rows with k ≤ r < a count the exact final gap. -/
theorem finiteExtended {n k : Nat} (pk : 2 ≤ k) (hn : 2*k+4 ≤ n) :
    sum (blockSum k) (n-1) ≤ H n (k+1) := by
  have blocks (b : Nat) (h : b+1 ≤ n) :
      sum (blockSum k) b ≤ sum (holes n (k+1)) (B b 2) := by
    induction b with
    | zero => exact Nat.le_refl _
    | succ b ih =>
      rw [sum,pas2,sumSpan]
      apply Nat.add_le_add (ih (by omega))
      apply sumLe
      intro i hi
      unfold contribution
      split
      · next kr => exact rowLower pk kr hi h
      · omega
  apply Nat.le_trans (blocks (n-1) (by omega))
  apply sumMono
  have := mono (show n-1 ≤ n by omega) 2
  omega

theorem reflected {a k r : Nat} (pk : 2 ≤ k) (kr : k ≤ r) (ha : 2*r+2 ≤ a) :
    firstGap k r - 1 ≤ contribution k a r ∧
    firstGap k r - 1 ≤ contribution k a (a-1-r) := by
  let t := a-1-r
  have rt : r < t := by unfold t;omega
  have j := jump pk ha
  have g : firstGap k r ≤ delta k a r := by
    unfold delta altGap firstGap
    rw [if_neg (show r+1≠a by omega),if_neg (show r+2≠a by omega)]
    omega
  have gt : firstGap k r ≤ delta k a t := by
    have le := mono (show r-1 ≤ t-1 by omega) (k-1)
    have cv := convex (l:=0) (u:=r-1) (v:=t) (h:=a-2) (show 0 < k-1 by omega)
      (by omega) (by omega) (by unfold t;omega)
    rw [small (show 0 < k-1 by omega)] at cv
    unfold delta altGap firstGap
    rw [if_neg (show t+1≠a by unfold t;omega),if_neg (show t+2≠a by unfold t;omega)]
    omega
  change _ ∧ firstGap k r - 1 ≤ contribution k a t
  unfold contribution
  rw [if_pos kr,if_pos (show k ≤ t by omega)]
  omega

theorem leftSum {k a : Nat} (pk : 2 ≤ k) (f : Nat → Nat)
    (hf : ∀ r, k ≤ r → 2*r+2 ≤ a → firstGap k r - 1 ≤ f r) :
    term k a ≤ sum f ((a-2)/2+1) := by
  have bound (z : Nat) (hz : 2*z+2 ≤ a) : B z k ≤ sum f (z+1) + (z+1-k) := by
    induction z with
    | zero => rw [small (show 0 < k by omega)]; omega
    | succ z ih =>
      have rec := ih (by omega)
      by_cases good : k ≤ z+1
      · have hb : B z (k-1) - 1 ≤ f (z+1) := hf _ good hz
        have bs : B (z+1) k = B z k + B z (k-1) := by
          simpa only [show k-1+1=k by omega] using pascal z (k-1)
        rw [bs,sum]
        omega
      · rw [small (show z+1 < k by omega)]
        omega
  unfold term
  by_cases large : 2 ≤ a
  · have := bound ((a-2)/2) (by omega)
    omega
  · rw [small (show (a-2)/2 < k by omega)]
    omega

theorem reversed (f : Nat → Nat) (a b : Nat) (le : b ≤ a) :
    sum (fun i => f (a-1-i)) b + sum f (a-b) = sum f a := by
  induction b with
  | zero => simp [sum]
  | succ b ih =>
    have e := ih (by omega)
    rw [show a-b=a-(b+1)+1 by omega] at e
    have step : sum f (a-(b+1)+1) = sum f (a-(b+1)) + f (a-(b+1)) := rfl
    rw [step] at e
    rw [sum,show a-1-b=a-(b+1) by omega]
    omega

theorem doubleBlock (k a : Nat) (pk : 2 ≤ k) :
    2*term k a ≤ blockSum k a := by
  by_cases large : 2 ≤ a
  · let f := contribution k a
    let l := (a-2)/2+1
    have le : 2*l ≤ a := by unfold l;omega
    have lo : term k a ≤ sum f l := leftSum pk _ (fun _ kr ha => (reflected pk kr ha).1)
    have hi : term k a ≤ sum (fun i => f (a-1-i)) l :=
      leftSum pk _ (fun _ kr ha => (reflected pk kr ha).2)
    have full := reversed f a l (by omega)
    have more := sumMono f (show l ≤ a-l by omega)
    change 2*term k a ≤ sum f a
    omega
  · unfold term
    rw [small (show (a-2)/2 < k by omega)]
    omega

/-- Pairing the rows gives a factor of two in the finite lower bound. -/
theorem double25 {n k : Nat} (pk : 2 ≤ k) (hn : 2*k+4 ≤ n) :
    2*sum (term k) (n-1) ≤ H n (k+1) := by
  have h (m : Nat) : 2*sum (term k) m ≤ sum (blockSum k) m := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [sum,sum,Nat.mul_add]
      exact Nat.add_le_add ih (doubleBlock k m pk)
  exact Nat.le_trans (h _) (finiteExtended pk hn)

end GP.Gaps

-- Lower
namespace GP.Gaps
open Rows
set_option maxHeartbeats 1500000
/-- Finite lower bound after (25), with denominators cleared. -/
theorem doubled19 {n k : Nat} (pk : 2 ≤ k) (hn : 2*k+4 ≤ n) :
    2*(n-(2*k+4))^(k+1) ≤ 2^k * fac (k+1) * (H n (k+1) + n*n) := by
  let m := (n-3)/2
  have sm : 2*m+2 ≤ n-1 := by unfold m; omega
  have span := Nat.le_trans (Nat.mul_le_mul_left 2 (sumMono (term k) sm)) (double25 pk hn)
  have f := twiceBlocks k m
  have mm := Nat.mul_le_mul (show 2*m ≤ n by omega) (show m+1 ≤ n by omega)
  rw [Nat.mul_assoc] at mm
  have h : 2*(2*B m (k+1)) ≤ H n (k+1) + n*n := by omega
  have q := falling m (k+1) (m-k) (by unfold m; omega)
  have t : n-(2*k+4) ≤ 2*(m-k) := by unfold m; omega
  have left : (n-(2*k+4))^(k+1) ≤ 2^k * fac (k+1) * (2*B m (k+1)) := by
    calc
      _ ≤ (2*(m-k))^(k+1) := Nat.pow_le_pow_left t _
      _ = 2^k * (2 * (m-k)^(k+1)) := by rw [Nat.mul_pow, Nat.pow_succ 2, Nat.mul_assoc]
      _ ≤ 2^k * (2 * (fac (k+1)*B m (k+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q)
      _ = 2^k * fac (k+1) * (2*B m (k+1)) := by
        rw [← Nat.mul_assoc 2, Nat.mul_comm 2 (fac _), Nat.mul_assoc (fac _), Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 left)
  rw [← Nat.mul_assoc 2,Nat.mul_comm 2 (2^k * fac _),Nat.mul_assoc (2^k * fac _)]
  exact Nat.mul_le_mul_left _ h

theorem triangles {n : Nat} (hn : 8 ≤ n) :
    (n-8)^3 ≤ 12*(H n 3+n*n) := by
  have t : 2*(n-8)^3 ≤ 24*(H n 3+n*n) := doubled19 (k:=2) (by decide) hn
  omega

end GP.Gaps

-- Check
/- Axiom report and theorem types for finite gaps. -/
#print axioms GP.Gaps.oneMissing
#print axioms GP.Gaps.removeLeast
#print axioms GP.Gaps.loseAtMostOne
#print axioms GP.Gaps.predPascal
#print axioms GP.Gaps.denseSize
#print axioms GP.Gaps.high
#print axioms GP.Gaps.extendedGap
#print axioms GP.Gaps.twinCount
#print axioms GP.Gaps.twoRemoved
#print axioms GP.Gaps.positive
#print axioms GP.Gaps.firstReal
#print axioms GP.Gaps.otherReal
#print axioms GP.Gaps.fullRunner
#print axioms GP.Gaps.example32
#print axioms GP.Gaps.rowLower
#print axioms GP.Gaps.finiteExtended
#print axioms GP.Gaps.reflected
#print axioms GP.Gaps.leftSum
#print axioms GP.Gaps.reversed
#print axioms GP.Gaps.doubleBlock
#print axioms GP.Gaps.double25
#print axioms GP.Gaps.doubled19
#print axioms GP.Gaps.triangles
#check @GP.Gaps.fullRunner
#check @GP.Gaps.example32
#check @GP.Gaps.finiteExtended
#check @GP.Gaps.double25
#check @GP.Gaps.doubled19
#check @GP.Gaps.triangles
