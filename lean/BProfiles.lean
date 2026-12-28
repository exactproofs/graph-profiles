import GraphCounts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace GP.Marked
open GP GP.Rows
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/-- Coordinates are counts of unordered cliques in the ordinary graph model. -/
def profile (d : ℕ) (G : Graph) := (c G.rel G.w 2, c G.rel G.w d)

def spectrum (P : Graph → Prop) (n d : ℕ) :=
  ((Finset.range (B n 2 + 1)) ×ˢ (Finset.range (B n d + 1))).filter
    (fun z => ∃ G : Graph, G.size = n ∧ P G ∧ profile d G = z)

def free : Graph → Prop := fun _ => True
def fixedBlock (Q : Graph) (G : Graph) : Prop := ∃ A : Graph, G = Q.join A

theorem member {P : Graph → Prop} {n d : ℕ} {z : ℕ × ℕ} :
    z ∈ spectrum P n d ↔ ∃ G : Graph, G.size = n ∧ P G ∧ profile d G = z := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, ?_⟩
  rintro ⟨G,rfl,h,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (cap G.rel G.w 2)),
     Finset.mem_range.mpr (Nat.lt_succ_of_le (cap G.rel G.w d))⟩,G,rfl,h,rfl⟩

theorem sub {P T : Graph → Prop} {n d : ℕ} (h : ∀ G, P G → T G) :
    spectrum P n d ⊆ spectrum T n d := by
  intro z hz
  obtain ⟨G,e,p,cg⟩ := member.mp hz
  exact member.mpr ⟨G,e,h G p,cg⟩

theorem sumRange (f : ℕ → ℕ) (b : ℕ) :
    (∑ i ∈ Finset.range b, f i) = GP.Rows.sum f b := by
  induction b with
  | zero => simp [GP.Rows.sum]
  | succ b ih => rw [Finset.sum_range_succ,ih,GP.Rows.sum]

/-- Comparison with the pre-existing double indicator sum, including both endpoints. -/
theorem countFree (n d : ℕ) : (spectrum free n d).card = M n d := by
  unfold spectrum M
  rw [Finset.card_filter,Finset.sum_product]
  simp only [sumRange]
  apply GP.Rows.sumEq
  intro E
  apply GP.Rows.sumEq
  intro q
  have eq : (∃ G : Graph, G.size = n ∧ free G ∧ profile d G = (E,q)) ↔ Row n E d q := by
    simp [free,profile,Row]
  simp only [eq,flag]

theorem profileJoin (Q A : Graph) {d : ℕ} (hd : 1 ≤ d) :
    profile d (Q.join A) = profile d Q + profile d A := by
  cases d with
  | zero => omega
  | succ k =>
    exact Prod.ext (GP.Rows.union Q A 1) (GP.Rows.union Q A k)

/-- No cross edges. The available profiles are exactly a translate. -/
theorem translated (Q : Graph) {n d : ℕ} (hn : Q.size ≤ n) (hd : 1 ≤ d) :
    spectrum (fixedBlock Q) n d =
      (spectrum free (n-Q.size) d).image (fun z => profile d Q + z) := by
  ext z
  constructor
  · intro h
    obtain ⟨_,sz,⟨A,rfl⟩,rfl⟩ := member.mp h
    rw [unionSize] at sz
    exact Finset.mem_image.mpr ⟨profile d A,member.mpr ⟨A,by omega,trivial,rfl⟩,
      (profileJoin Q A hd).symm⟩
  intro h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨A,sz,_,rfl⟩ := member.mp hz
  exact member.mpr ⟨Q.join A,by rw [unionSize];omega,⟨A,rfl⟩,profileJoin Q A hd⟩

theorem countBlock (Q : Graph) {n d : ℕ} (hn : Q.size ≤ n) (hd : 1 ≤ d) :
    (spectrum (fixedBlock Q) n d).card = M (n-Q.size) d := by
  rw [translated Q hn hd,Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h),countFree]

theorem bounds (Q : Graph) {P : Graph → Prop} {n d : ℕ}
    (hn : Q.size ≤ n) (hd : 1 ≤ d) (keep : ∀ A, P (Q.join A)) :
    M (n-Q.size) d ≤ (spectrum P n d).card ∧ (spectrum P n d).card ≤ M n d := by
  rw [←countBlock Q hn hd,←countFree n d]
  exact ⟨Finset.card_le_card (sub (by rintro _ ⟨A,rfl⟩;exact keep A)),
    Finset.card_le_card (sub (fun _ _ => trivial))⟩

end GP.Marked
