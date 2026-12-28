import QBase

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


variable (R : Relation)
theorem lin (w : Pop) (f g : Cell → ℝ) (a b : ℝ) :
    add w (fun p => a*f p+b*g p)=a*add w f+b*add w g := by
  induction w with
  | nil => simp
  | cons x w h => rw [add_cons,add_cons,add_cons,h];ring

theorem monoAdd {w : Pop} (h : OK w) {f g : Cell → ℝ}
    (l : ∀ p∈w, f p≤g p) : add w f ≤ add w g := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [add_cons,add_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (l x (by simp)) (h x (by simp)))
      (ih (ok_tail h) (fun p hp => l p (by simp [hp])))

theorem swapAdd (w u : Pop) (f : Cell → Cell → ℝ) :
    add w (fun x => add u (f x))=add u (fun y => add w (fun x => f x y)) := by
  induction w with
  | nil => simp [add]
  | cons x w h =>
    simp only [add_cons,h]
    simpa only [one_mul] using (lin u (f x) (fun y => add w (fun a => f a y)) x.2 1).symm

theorem filterSum (w : Pop) (F : Cell → Bool) (f : Cell → ℝ) :
    add (w.filter F) f = add w (fun y => if F y then f y else 0) := by
  induction w with
  | nil => rfl
  | cons x w h =>
    cases h1 : F x <;> simp [List.filter_cons,h1,h]

theorem nearComm (w : Pop) (x y : Cell) :
    near R (near R w x) y=near R (near R w y) x := by
  simp only [near,List.filter_filter]
  congr 1;funext p;exact Bool.and_comm _ _

theorem nearSelf (w : Pop) (x : Cell) : near R (x::w) x=near R w x := by
  simp [near,List.filter_cons,R.irr]

def star (w : Pop) (f : Cell → ℝ) (k : Nat) :=
  add w (fun p => f p*num R (near R w p) k)

theorem starCons (w : Pop) (x : Cell) (f : Cell → ℝ) (k : Nat) :
    star R (x::w) f (k+1)=star R w f (k+1)+
      x.2*(f x*num R (near R w x) (k+1)+star R (near R w x) f k) := by
  unfold star
  rw [add_cons,nearSelf]
  let g := fun p : Cell => if R.edge x.1 p.1 then f p*num R (near R (near R w x) p) k else 0
  have gval : add w g=add (near R w x) (fun p => f p*num R (near R (near R w x) p) k) :=
    (filterSum w _ _).symm
  have p : (fun y => f y*num R (near R (x::w) y) (k+1))=
      fun y => 1*(f y*num R (near R w y) (k+1))+x.2*g y := by
    funext y
    have e : near R (x::w) y = if R.edge x.1 y.1 then x::near R w y else near R w y := by
      simp only [near,List.filter_cons,R.sym y.1 x.1]
    rw [e];unfold g
    split
    · rw [num_step,nearComm R w y x];ring
    · ring
  rw [p,lin w (fun y => f y*num R (near R w y) (k+1)) g,gval]
  ring

theorem starOne (w : Pop) (k : Nat) :
    add w (fun p => num R (near R w p) k)=((k:ℝ)+1)*num R w (k+1) := by
  suffices H : star R w (fun _ => 1) k=((k:ℝ)+1)*num R w (k+1) by
    simpa only [star,one_mul] using H
  induction k generalizing w with
  | zero => simp [star,num_one,mass]
  | succ k h =>
    induction w with
    | nil => simp [star]
    | cons x w ih => rw [starCons,ih,h,num_step];push_cast;ring

theorem picked {w : Pop} (ok : OK w) (F : Cell → Bool) (k : Nat) :
    star R w (fun p => if F p then 1 else 0) k ≤ (k:ℝ)*num R w (k+1)+num R (w.filter F) (k+1) := by
  induction k generalizing w with
  | zero =>
    simp only [star,num_zero,mul_one,Nat.cast_zero,zero_mul,zero_add,num_one,mass,filterSum]
    exact le_rfl
  | succ k h =>
    induction w with
    | nil => simp [star]
    | cons x w ih =>
      have wt := ok x (by simp)
      have main := ih (ok_tail ok)
      have aux := h (ok_near R (ok_tail ok) x)
      rw [starCons,num_step,List.filter_cons]
      push_cast at *
      split
      · have e : near R (w.filter F) x = (near R w x).filter F := by
          simp only [near,List.filter_filter];congr 1;funext p;exact Bool.and_comm _ _
        rw [num_step,e]
        linarith only [main,mul_le_mul_of_nonneg_left aux wt]
      · have q : star R (near R w x) (fun p => if F p then 1 else 0) k ≤
            ((k:ℝ)+1)*num R (near R w x) (k+1) := by
          rw [←starOne]
          apply monoAdd (ok_near R (ok_tail ok) x)
          intro p _
          dsimp only
          split
          · simp
          · rw [zero_mul];exact num_pos R (ok_near R (ok_near R (ok_tail ok) x) p) _
        linarith only [main,mul_le_mul_of_nonneg_left q wt]

end GP.Q
