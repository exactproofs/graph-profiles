import GraphCounts
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def choose2 (n : ℝ) := n*(n-1)/2
def choose3 (n : ℝ) := n*(n-1)*(n-2)/6
def choose4 (n : ℝ) := n*(n-1)*(n-2)*(n-3)/24
def ref2 (s a b : ℝ) := choose2 s*a^2+s*a*b
def ref3 (s a b : ℝ) := choose3 s*a^3+choose2 s*a^2*b
def ref4 (s a b : ℝ) := choose4 s*a^4+choose3 s*a^3*b
abbrev Cell := Nat × ℝ
abbrev Pop := List Cell
def OK (w : Pop) := ∀ p∈w, 0≤p.2

def add (w : Pop) (f : Cell → ℝ) := (w.map (fun p => p.2*f p)).sum
def mass (w : Pop) := add w (fun _ => 1)
variable (R : Relation)
def near (w : Pop) (p : Cell) := w.filter (fun q => R.edge p.1 q.1)
def walk (F : Pop → ℝ) : Pop → ℝ
  | [] => 0
  | x::w => walk F w + x.2 * F (near R w x)
def num (w : Pop) : Nat → ℝ
  | 0 => 1
  | d+1 => walk R (fun v => num v d) w
@[simp] theorem num_step (w : Pop) (x : Cell) (d : Nat) :
    num R (x::w) (d+1)=num R w (d+1)+x.2*num R (near R w x) d := rfl
@[simp] theorem num_nil (d : Nat) : num R [] (d+1)=0 := rfl
@[simp] theorem num_zero (w : Pop) : num R w 0=1 := rfl
@[simp] theorem add_cons (x : Cell) (w : Pop) (f : Cell → ℝ) :
    add (x::w) f=x.2*f x+add w f := by simp [add]
@[simp] theorem mass_cons (x : Cell) (w : Pop) : mass (x::w)=x.2+mass w := by simp [mass]
@[simp] theorem add_nil (f : Cell → ℝ) : add [] f=0 := rfl
@[simp] theorem mass_nil : mass []=0 := rfl

theorem num_one (w : Pop) : num R w 1=mass w := by
  induction w with
  | nil => rfl
  | cons x w h => rw [num_step R _ _ 0,num_zero,mass_cons,mul_one,h,add_comm]
theorem ok_tail {w : Pop} {x : Cell} (h : OK (x::w)) : OK w :=
  fun p hp => h p (by simp [hp])
theorem ok_near {w : Pop} (h : OK w) (x : Cell) : OK (near R w x) :=
  fun p hp => h p (List.mem_filter.mp hp).1

theorem num_pos {w : Pop} (h : OK w) (d : Nat) : 0 ≤ num R w d := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    induction w with
    | nil => simp
    | cons x w g =>
      rw [num_step]
      exact add_nonneg (g (ok_tail h)) (mul_nonneg (h _ (by simp)) (ih (ok_near R (ok_tail h) x)))

end GP.Q
