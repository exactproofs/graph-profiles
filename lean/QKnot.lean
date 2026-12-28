import QCurve

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def rem (k : Bool) (x : ℝ) :=
  if k then (x^2-3*x^3+2*x^4)/5 else (x^2-x^3)/10
def main (k : Bool) (x : ℝ) :=
  if k then ((1-x)^2*(1-2*x)*(1-3*x))/10 else 3*((1-x)^2*(1-2*x))/20
def knot (k : Bool) (n : ℝ) (i : ℕ) :=
  (main k (u i)-∑ j ∈ Finset.range i, rem k (u j))*n^(d k+2)
def area (k : Bool) (n : ℝ) (i : ℕ) (t : ℝ) := knot k n i+J k n i n-J k n i t

theorem u_next (i : ℕ) : u (i+1)=u i/(1+u i) := by
  unfold u;push_cast
  have := Nat.cast_nonneg (α:=ℝ) i
  field_simp
theorem firstE (n : ℝ) (i : ℕ) : edge n i n=start n i := by unfold edge start;ring
theorem lastE (n : ℝ) (i : ℕ) : edge n i (stop n i)=start n (i+1) := by
  unfold edge start stop
  have := up i
  rw [u_next];field_simp;ring
theorem lastG (k : Bool) (n : ℝ) (i : ℕ) :
    g k n i (stop n i)=g k n (i+1) n := by
  have := up i
  unfold g stop
  rw [u_next]
  cases k <;> norm_num [amp] <;> field_simp <;> ring
theorem firstA (k : Bool) (n : ℝ) (i : ℕ) :
    area k n i n=knot k n i := by simp [area]
theorem delta (k : Bool) (n : ℝ) (i : ℕ) :
    J k n i n-J k n i (stop n i) =
      (main k (u (i+1))-main k (u i)-rem k (u i))*n^(d k+2) := by
  have := up i
  rw [u_next]
  cases k <;> norm_num [J,amp,stop,main,rem,d] <;> field_simp <;> ring
theorem lastA (k : Bool) (n : ℝ) (i : ℕ) :
    area k n i (stop n i)=area k n (i+1) n := by
  rw [firstA,area,add_sub_assoc,delta]
  unfold knot;rw [Finset.sum_range_succ];ring

end GP.Q
