import Algebra
import Source
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


variable (R : Relation)
theorem within {u w : Word} (h : u.Sublist w) :
    total (deg R w) u ≤ c R w 2 + c R u 2 := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons x h ih =>
    rw [inc, edgeCons]
    have := (h.filter (R.edge x)).length_le
    unfold deg at *
    omega
  | cons₂ x h ih =>
    rw [total,degHead,inc,edgeCons,edgeCons R x]
    have := (h.filter (R.edge x)).length_le
    unfold deg at *
    omega

theorem across {u w : Word} (h : u.Sublist w) :
    total (deg R w) u + u.length*u.length ≤ 2*c R u 2 + u.length*w.length := by
  rw [←hand]
  suffices general : ∀ v, total (deg R w) v + v.length*u.length ≤
      total (deg R u) v + v.length*w.length from general u
  intro v
  induction v with
  | nil => simp [total]
  | cons x v ih =>
    have diff : deg R w x + u.length ≤ deg R u x + w.length := by
      clear ih
      unfold deg
      induction h with
      | slnil => simp
      | cons a _ g => rw [List.filter_cons,List.length_cons];split <;> (try simp only [List.length_cons]) <;> omega
      | cons₂ a _ g =>
        rw [List.filter_cons,List.filter_cons,List.length_cons,List.length_cons]
        split <;> (try simp only [List.length_cons]) <;> omega
    rw [total,total,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    omega

def second (w v : Word) := total (fun y => deg R w y * deg R w y) v

theorem increase (x : Nat) (w v : Word) :
    second R (x::w) v = second R w v +
      2 * total (deg R w) (v.filter (R.edge x)) + deg R v x := by
  induction v with
  | nil => rfl
  | cons y v ih =>
    unfold second at *
    rw [total,total,ih]
    simp only [deg,List.filter_cons,R.sym y x] at *
    cases h : R.edge x y <;> simp only [h, Bool.false_eq_true,if_false,if_true,
      List.length_cons,total,Nat.succ_mul,Nat.mul_succ,deg] <;> omega

theorem wedges (w : Word) : second R w w ≤ 3*c R w 3 + w.length*c R w 2 := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons x w ih =>
    have h : (w.filter (R.edge x)).Sublist w := List.filter_sublist _
    have := within R h
    have := across R h
    rw [show second R (x::w) (x::w)=second R (x::w) w + deg R (x::w) x*deg R (x::w) x
      by rfl,degHead,increase,cons R x w 2,edgeCons,List.length_cons,Nat.succ_mul w.length,Nat.mul_add w.length,
      Nat.mul_comm w.length (List.length _)]
    rw [show 2+1=3 by rfl]
    unfold deg at *
    omega

theorem squaresNonneg (w : Word) (a : Int) :
    0 ≤ (second R w w : Int)-2*a*(2*(c R w 2 : Int))+a*a*w.length := by
  rw [show 2*(c R w 2 : Int) = (total (deg R w) w : Int) by rw [hand, Int.ofNat_mul];rfl]
  suffices gen : ∀ v : Word,
      0 ≤ (second R w v : Int)-2*a*total (deg R w) v+a*a*v.length from gen w
  intro v
  induction v with
  | nil => simp [second,total]
  | cons y v ih =>
    unfold second at *
    rw [total,total,List.length_cons,Int.ofNat_add,Int.ofNat_mul,Int.ofNat_add,Int.ofNat_add]
    apply Int.le_trans (Int.add_nonneg ih (nn (deg R w y-a)))
    rw [show ((1:Nat):Int)=1 by rfl]
    generalize (deg R w y : Int) = t, (v.length : Int) = r, (total (deg R w) v : Int) = p
    ipoly

theorem positive (w : Word) (d : Int) :
    0 ≤ energy w.length (c R w 2) (c R w 3) d := by
  have g : (second R w w : Int) ≤ 3*(c R w 3 : Int)+(w.length : Int)*c R w 2 := by
    simpa only [Int.ofNat_add,Int.ofNat_mul] using Int.ofNat_le.mpr (wedges R w)
  have f := squaresNonneg R w (w.length-d)
  unfold energy
  have h : 0 ≤ 3*(c R w 3 : Int)+(w.length : Int)*c R w 2 - (second R w w : Int) := by omega
  apply Int.le_trans (Int.add_nonneg f h)
  generalize (w.length : Int)=r, (c R w 2 : Int)=e, (c R w 3 : Int)=q
  ipoly

end GP.Tri
