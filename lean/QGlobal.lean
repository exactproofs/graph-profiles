import QKnot
import QSec

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


structure Pt (n : ℝ) where
  i : ℕ
  t : ℝ
  l : stop n i ≤ t
  h : t ≤ n
namespace Pt
variable {n : ℝ} (k : Bool) (x y z : Pt n)
def e := edge n x.i x.t
def val := g k n x.i x.t
def sumA := area k n x.i x.t
structure Chain : Prop where
  order : x.e ≤ y.e
  mono : x.val k ≤ y.val k
  lip : y.val k-x.val k ≤ 12*pw k n*(y.e-x.e)
  lo : x.val k*(y.e-x.e) ≤ y.sumA k-x.sumA k
  hi : y.sumA k-x.sumA k ≤ y.val k*(y.e-x.e)

theorem Chain.trans (p : Chain k x y) (q : Chain k y z) : Chain k x z := by
  refine ⟨p.order.trans q.order,p.mono.trans q.mono,?_,?_,?_⟩
  · linarith only [p.lip,q.lip]
  · linarith only [p.lo,q.lo,mul_le_mul_of_nonneg_right p.mono (sub_nonneg.mpr q.order)]
  linarith only [p.hi,q.hi,mul_le_mul_of_nonneg_right q.mono (sub_nonneg.mpr p.order)]
theorem within (hn : 0<n) (idx : x.i=y.i) (h : y.t≤x.t) : Chain k x y := by
  have l := x.l
  rw [idx] at l
  have E : edge n y.i x.t ≤ edge n y.i y.t := by
    rcases h.eq_or_lt with he|lt
    · rw [he]
    exact (rev y.l lt).le
  have v := revG k hn y.l h
  have t := (sBounds (i:=y.i) k ((side hn y.i).1.le.trans l) x.h).2
  have j := stepJ k hn y.l h
  constructor <;> simp only [e,val,sumA,area,idx]
  · exact E
  · exact v
  · exact (stepG k hn y.l h).2.trans
      (mul_le_mul_of_nonneg_right (t.1.trans t.2) (sub_nonneg.mpr E))
  · linarith only [j.1]
  linarith only [j.2]
def left (hn : 0<n) (i : ℕ) : Pt n := ⟨i,n,(side hn i).2.le,le_rfl⟩
def right (hn : 0<n) (i : ℕ) : Pt n := ⟨i,stop n i,le_rfl,(side hn i).2.le⟩
theorem join (hn : 0<n) (i : ℕ) : Chain k (right hn i) (left hn (i+1)) := by
  constructor <;> simp [right,left,e,val,sumA,lastE,lastG,lastA,firstE]
theorem before (hn : 0<n) (h : x.i<y.i) : Chain k x y := by
  have reach (i : ℕ) (hl : x.i < i) : Chain k x (left hn i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases eq : x.i=i
      · exact Chain.trans k x (right hn i) _ (within k x _ hn eq (by simp [right,←eq,x.l])) (join k hn i)
      exact Chain.trans k x (left hn i) _ (ih (by omega))
        (Chain.trans k _ (right hn i) _ (within k _ _ hn rfl (side hn i).2.le) (join k hn i))
  exact Chain.trans k x _ y (reach _ h) (within k _ _ hn rfl y.h)
theorem compare (hn : 0<n) (h : x.e≤y.e) : Chain k x y := by
  rcases lt_trichotomy x.i y.i with l|eq|r
  · exact before k x y hn l
  · apply within k x y hn eq
    unfold e at h;rw [eq] at h
    have a := x.l; rw [eq] at a
    exact le_of_not_gt fun t => (not_le.mpr (rev a t)) h
  have c := before k y x hn r
  have E := le_antisymm h c.order
  have H := c.hi
  have L := c.lo
  have T := c.lip
  rw [E,sub_self,mul_zero] at H L T
  have eqv : x.val k=y.val k := by linarith only [c.mono,T]
  have eqa : x.sumA k=y.sumA k := by linarith only [H,L]
  constructor <;> simp [E,eqv,eqa]

end Pt
end GP.Q
