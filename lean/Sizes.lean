import EditCore
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- An intentionally generous absolute cutoff for both small orders. -/
def cutoff34 : Nat := 1048576^8+1
def C34 : Nat := 2^60

structure Measure (n k W : Nat) : Prop where
  order : k=1 ∨ k=2
  large : 8 ≤ W
  small : 100000 * side W ≤ n
  jump : 7*n^k ≤ (side W)^(k+1)
  loss : side W ≤ 256*(root n (k+1))^k
  sparse : (side W)^(k+2) ≤ 2^32*n^(k+1)

theorem measure (n k : Nat) (big : cutoff34≤n) (ord : k=1 ∨ k=2) :
    ∃ W, Measure n k W := by
  let h := if k=1 then 8 else 6
  have hp : 1≤h := by unfold h;split <;> decide
  have hu : h≤8 := by unfold h;split <;> decide
  have low : 6≤h := by unfold h;split <;> decide
  have hn : 1≤n := by unfold cutoff34 at big;omega
  let r := root n h
  have l : n ≤ r^h := (rootBounds n h hn hp).1
  have t : 1048576 < r := by
    apply orderPower (k:=h)
    apply Nat.lt_of_lt_of_le _ l
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hu) big
  let a := r-1
  have x : a^h < n := (rootSpec n h hn hp).2.1
  have ha : 1048576≤a := by unfold a;omega
  have pos : 1≤a := by omega
  have hi : side (2*r) ≤ 256*a^4 := by
    have := Nat.pow_le_pow_left (show 2*r ≤ 4*a by unfold a;omega) 4
    rw [Nat.mul_pow 4] at this
    exact this
  have mid : 100000*side (2*r) ≤ n := by
    have sq := Nat.pow_le_pow_left ha 2
    have mul := Nat.mul_le_mul_right (a^4) (show 100000*256≤a^2 by omega)
    rw [← Nat.pow_add,Nat.mul_assoc] at mul
    exact Nat.le_trans (Nat.mul_le_mul_left _ hi) (Nat.le_trans mul
      (Nat.le_trans (Nat.pow_le_pow_right pos low) (Nat.le_of_lt x)))
  have cap : a^4 ≤ (root n (k+1))^k := by
    have b := (rootSpec n (k+1) hn (by omega)).2.2
    apply orderRoot (k:=k+1) (by omega)
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm k,Nat.pow_mul (root n (k+1))]
    apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_lt x) b) k)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right pos (by
      rcases ord with rfl|rfl <;> decide)
  refine ⟨2*r,ord,by omega,mid,?_,Nat.le_trans hi (Nat.mul_le_mul_left _ cap),?_⟩
  · have eq : h*k=4*(k+1) := by rcases ord with rfl|rfl <;> decide
    have b := Nat.pow_le_pow_left l k
    rw [← Nat.pow_mul,eq] at b
    unfold side
    rw [← Nat.pow_mul,Nat.mul_pow]
    exact Nat.mul_le_mul (by rcases ord with rfl|rfl <;> decide) b
  · have b := Nat.pow_le_pow_left hi (k+2)
    rw [Nat.mul_pow,← Nat.pow_mul] at b
    apply Nat.le_trans b
    have lb : 4*(k+2) ≤ h*(k+1) := by rcases ord with rfl|rfl <;> decide
    have d := Nat.pow_le_pow_right pos lb
    rw [Nat.pow_mul a h] at d
    exact Nat.mul_le_mul (by rcases ord with rfl|rfl <;> decide)
      (Nat.le_trans d (Nat.pow_le_pow_left (Nat.le_of_lt x) _))

theorem sidePos {W : Nat} (h : 8≤W) : 1≤side W := Nat.pow_pos (by omega)

end GP.Digits.Next
