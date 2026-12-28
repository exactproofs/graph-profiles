import Init

/- Arithmetic certificates for dense rows. Lean 4.14, no mathlib.
   This file only uses integer arithmetic. -/
namespace RowBounds.Digits

def blocks (l q : Nat) := q / (l*l)
def leftDigit (l q : Nat) := (q % (l*l)) / l
def unitDigit (l q : Nat) := (q % (l*l)) % l
def helpers (l q : Nat) := blocks l q + 2
def spokes (l q : Nat) :=
  2*l*(blocks l q) + leftDigit l q + l + unitDigit l q + 1

theorem digits (l q : Nat) (hl : 0 < l) :
    leftDigit l q < l ∧ unitDigit l q < l ∧
    q = l*l*blocks l q + l*leftDigit l q + unitDigit l q := by
  let r := q % (l*l)
  have he := Nat.div_add_mod q (l*l)
  have hr := Nat.div_add_mod r l
  have hm := Nat.mod_lt q (Nat.mul_pos hl hl)
  have hy : r / l < l := (Nat.div_lt_iff_lt_mul hl).2 hm
  have hx := Nat.mod_lt r hl
  unfold blocks leftDigit unitDigit
  exact ⟨hy,hx,by dsimp [r] at hr; omega⟩

theorem spoke_bound (l q : Nat) (hl : 0 < l) :
    spokes l q ≤ 2*l*helpers l q := by
  obtain ⟨hy,hx,_⟩ := digits l q hl
  unfold spokes helpers
  rw [Nat.mul_add]
  omega

theorem helper_bound (l q : Nat) : l*l*helpers l q ≤ q + 2*(l*l) := by
  unfold helpers blocks
  rw [Nat.mul_add]
  have h := Nat.div_add_mod q (l*l)
  omega

theorem tile_cost (l q v f e s : Nat) (hl : 0 < l) (hls : 2*l ≤ s)
    (hs : s*s ≤ e) (hw : 4*(v+helpers l q) ≤ s) (hf : f ≤ v*v) :
    f + spokes l q + l*l ≤ e := by
  have h1 := Nat.mul_le_mul hls hls
  have hv : 4*v ≤ s := by omega
  have h2 := Nat.mul_le_mul hv hv
  have h3 := Nat.mul_le_mul hls (show 4*helpers l q ≤ s by omega)
  have h4 := spoke_bound l q hl
  rw [show 2*l*(2*l) = 2*2*(l*l) by ac_rfl] at h1
  rw [show 4*v*(4*v) = 4*4*(v*v) by ac_rfl] at h2
  rw [show 2*l*(4*helpers l q) = 4*(2*l*helpers l q) by ac_rfl] at h3
  omega

/-- Two sufficient conditions for the remaining bipartite core to fit e edges. -/
theorem room (r a e : Nat) (ha : a ≤ r)
    (h : 4*e + 2*r*a ≤ r*r ∨ ∃ u : Nat, e ≤ u*u ∧ 2*u+a ≤ r) :
    4*e ≤ (r-a)*(r-a) := by
  rcases h with h | ⟨u,hu,hr⟩
  · have eq : r*r + a*a = (r-a)*(r-a) + 2*r*a := by
      generalize hx : r-a = x
      have ex : r = x+a := by omega
      rw [ex, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul,
        Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_comm a x]
      omega
    omega
  · have ht : 2*u ≤ r-a := by omega
    have hh := Nat.mul_le_mul ht ht
    rw [show 2*u*(2*u) = 2*2*(u*u) by ac_rfl] at hh
    omega

theorem balanced (j : Nat) : (j*j)/4 = (j/2) * (j-j/2) := by
  generalize hx : j/2 = x
  have h : j = 2*x ∨ j = 2*x+1 := by omega
  rcases h with h|h
  · rw [h, show 2*x-x=x by omega, show 2*x*(2*x)=2*2*(x*x) by ac_rfl]; omega
  · rw [h, show 2*x+1-x=x+1 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add,
        Nat.one_mul, Nat.mul_one, Nat.mul_one, Nat.mul_add, Nat.mul_one,
        show 2*x*(2*x)=2*2*(x*x) by ac_rfl]
    omega

/-- Both sides have l vertices for the forced rectangle, and exactly the
    right number of additional unforced pairs can be selected. -/
theorem fill (l q v f e s r : Nat) (hl : 0 < l) (hls : 2*l ≤ s)
    (hs : s*s ≤ e) (hw : 4*(v+helpers l q) ≤ s) (hf : f ≤ v*v)
    (ha : v+helpers l q ≤ r)
    (h : 4*e + 2*r*(v+helpers l q) ≤ r*r ∨
       ∃ u : Nat, e ≤ u*u ∧ 2*u+(v+helpers l q) ≤ r) :
    let j := r-(v+helpers l q)
    l ≤ j/2 ∧ l ≤ j-j/2 ∧
    ∃ b : Nat, f + spokes l q + l*l + b = e ∧ l*l+b ≤ (j/2)*(j-j/2) := by
  let j := r-(v+helpers l q)
  have he := tile_cost l q v f e s hl hls hs hw hf
  have hj : 4*e ≤ j*j := room _ _ _ ha h
  have hlj : 2*l ≤ j := by
    apply Classical.byContradiction
    intro hb
    have hh := Nat.mul_lt_mul_of_lt_of_lt (show j < 2*l by omega) (show j < 2*l by omega)
    rw [show 2*l*(2*l) = 2*2*(l*l) by ac_rfl] at hh
    omega
  have hc : e ≤ (j/2)*(j-j/2) := by rw [← balanced]; omega
  exact ⟨by change l ≤ j/2; omega, by change l ≤ j-j/2; omega,
         e-(f+spokes l q+l*l),by omega,by change _ ≤ (j/2)*(j-j/2); omega⟩

/-- Four independent helpers, with labels i and j. -/
theorem four (t q : Nat) (ht : 0 < t) (hq : q < t*t) :
    ∃ i j : Nat, i<t ∧ j<t ∧ q=i+t*j ∧
      (1+i)+(t-i)+(t+j)+(t-j) = 3*t+1 := by
  have hi := Nat.mod_lt q ht
  have hj : q/t<t := (Nat.div_lt_iff_lt_mul ht).2 hq
  have he := Nat.div_add_mod q t
  exact ⟨q%t,q/t,hi,hj,by omega,by omega⟩

theorem overlap (t n B B' : Nat) (ht : n ≤ t*t)
    (h : B ≤ B'+(n-2)) (h' : B' ≤ B+(n-2)) :
    B ≤ B'+t*t ∧ B' ≤ B+t*t := by omega

/-- Adding an interval [P,Q] passing the low endpoint costs at most
    the two endpoint losses, without imposing any order on lo and hi. -/
theorem bridge (S : Nat → Prop) (P Q lo hi : Nat) (h : lo ≤ Q)
    (first : ∀ i, P ≤ i → i ≤ Q → S i)
    (path : ∀ i, lo ≤ i → i ≤ hi → S i) :
    ∀ i, P ≤ i → i ≤ hi → S i := by
  intro i h1 h2
  by_cases hh : i ≤ Q
  · exact first i h1 hh
  · exact path i (by omega) h2

/-- t = ceil(sqrt(2m)), b = ceil(2 sqrt t). The two strict conditions
    express minimality. Only the lower square condition for t is needed. -/
theorem threshold (m t b : Nat) (hm : 650 ≤ m) (ht : 2*m ≤ t*t)
    (hmin : (t-1)*(t-1) < 2*m) (hb : (b-1)*(b-1) < 4*t) :
    37 ≤ t ∧ 17*t ≤ m ∧ 2*b ≤ t ∧ 2*b*(2*b-1) ≤ m := by
  have ht0 : 37 ≤ t := by
    apply Classical.byContradiction
    intro h
    have h1 := Nat.mul_le_mul (show t ≤ 36 by omega) (show t ≤ 36 by omega)
    omega
  have hs : ∀ a : Nat, 1 ≤ a → (a-1)*(a-1) + 2*a = a*a + 1 := by
    intro a ha
    cases a with
    | zero => omega
    | succ x => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]; omega
  have hts := hs t (by omega)
  have ht1 := Nat.mul_le_mul_right t ht0
  have ht2 : 17*t ≤ m := by omega
  have hbt : 2*b ≤ t := by
    apply Classical.byContradiction
    intro h
    have he := hs b (by omega)
    have hcmp : t+1 ≤ 2*b := by omega
    have h1 := Nat.mul_le_mul hcmp hcmp
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_one,
       show 2*b*(2*b) = 2*2*(b*b) by ac_rfl] at h1
    have hh : 2*b ≤ 4*t+2 := by
      have hbb := Nat.mul_le_mul_right b (show 4 ≤ b by omega)
      omega
    omega
  refine ⟨ht0,ht2,hbt,?_⟩
  by_cases hz : b=0
  · simp [hz]
  have hbs := hs b (by omega)
  have he : 2*b*(2*b-1)+2*b = 4*(b*b) := by
    rw [← Nat.mul_succ, show (2*b-1).succ=2*b by omega]
    change 2*b*(2*b) = 2*2*(b*b)
    ac_rfl
  by_cases hl : 40 ≤ t
  · have hh := Nat.mul_le_mul_right t hl
    omega
  · have hsmall : b ≤ 13 := by
      apply Classical.byContradiction
      intro h
      have hh := Nat.mul_le_mul (show 13 ≤ b-1 by omega) (show 13 ≤ b-1 by omega)
      omega
    have hh := Nat.mul_le_mul (show 2*b ≤ 26 by omega) (show 2*b-1 ≤ 25 by omega)
    omega

theorem fails649 :
    (37-1)*(37-1) < 2*649 ∧ 2*649 ≤ 37*37 ∧
    (13-1)*(13-1) < 4*37 ∧ 4*37 ≤ 13*13 ∧ 649 < 2*13*(2*13-1) := by decide


/-- Count a rectangular prefix of an adjacency matrix by direct summation. -/
def sumBefore (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBefore f n + f n

theorem uniform (f : Nat → Nat) (a c : Nat) (h : ∀ i, i<a → f i=c) :
    sumBefore f a = a*c := by
  induction a with
  | zero => simp [sumBefore]
  | succ a ih =>
    rw [sumBefore, ih (by intro i hi; exact h i (by omega)), h a (by omega), Nat.succ_mul]

def pairs (M : Nat → Nat → Nat) (a b : Nat) :=
  sumBefore (fun i => sumBefore (M i) b) a

theorem rectangle (M : Nat → Nat → Nat) (l a b : Nat)
    (h : ∀ i j, i<l → j<l → M i j = 1) (ha : a ≤ l) (hb : b ≤ l) :
    pairs M a b = a*b := by
  unfold pairs
  apply uniform
  intro i hi
  have he := uniform (M i) b 1 (by intro j hj; exact h i j (by omega) (by omega))
  simpa using he

/-- Count one helper and two opposite-side neighbors per triangle.
    The values of M outside the forced square are unrestricted. -/
def tileCount (M : Nat → Nat → Nat) (l q : Nat) :=
  sumBefore (fun _ => pairs M l l) (blocks l q) +
  pairs M (leftDigit l q) l + pairs M (unitDigit l q) 1

theorem exact_tile (M : Nat → Nat → Nat) (l q : Nat) (hl : 0 < l)
    (h : ∀ i j, i<l → j<l → M i j = 1) : tileCount M l q = q := by
  obtain ⟨hy,hx,he⟩ := digits l q hl
  unfold tileCount
  rw [uniform _ _ (l*l) (by intro _ _; exact rectangle M l l l h (by omega) (by omega)),
      rectangle M l _ l h (by omega) (by omega),
      rectangle M l _ 1 h (by omega) (by omega),
      Nat.mul_one, Nat.mul_comm (blocks l q), Nat.mul_comm (leftDigit l q)]
  exact he.symm

theorem no_four {α : Type} (col : α → Nat) (bound : ∀ x, col x ≤ 2)
    (adj : α → α → Prop) (cross : ∀ x y, adj x y → col x ≠ col y)
    (a b c d : α) (ab : adj a b) (ac : adj a c) (ad : adj a d)
    (bc : adj b c) (bd : adj b d) (cd : adj c d) : False := by
  have ha := bound a
  have hb := bound b
  have hc := bound c
  have hd := bound d
  have h1 := cross a b ab
  have h2 := cross a c ac
  have h3 := cross a d ad
  have h4 := cross b c bc
  have h5 := cross b d bd
  have h6 := cross c d cd
  omega

theorem four_count (M : Nat → Nat → Nat) (t q : Nat)
    (ht : 0<t) (hq : q<t*t) (h : ∀ i j, i<t → j<t → M i j = 1) :
    ∃ i j : Nat, i<t ∧ j<t ∧
       (1+i)+(t-i)+(t+j)+(t-j) = 3*t+1 ∧ pairs M i 1 + pairs M j t = q := by
  obtain ⟨i,j,hi,hj,he,hp⟩ := four t q ht hq
  refine ⟨i,j,hi,hj,hp,?_⟩
  rw [rectangle M t i 1 h (by omega) ht, rectangle M t j t h (by omega) (by omega),
      Nat.mul_one, Nat.mul_comm j]
  exact he.symm

end RowBounds.Digits
