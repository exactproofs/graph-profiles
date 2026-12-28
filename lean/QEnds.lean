import QSum

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


variable (R : Relation)
theorem combined {w : Pop} (ok : OK w) (k : Nat) :
    add w (fun p => mass (near R w p)*num R (near R w p) k) ≤
      (k:ℝ)*num R w (k+1)*mass w+((k:ℝ)+2)*num R w (k+2) := by
  let f := fun (x y : Cell) => if R.edge y.1 x.1 then num R (near R w x) k else (0:ℝ)
  have ex (x : Cell) : mass (near R w x)*num R (near R w x) k=add w (f x) := by
    let r := num R (near R w x) k
    have e : add (near R w x) (fun _ => r)=mass (near R w x)*r := by
      generalize near R w x=v
      induction v with
      | nil => simp
      | cons p v ih => rw [add_cons,mass_cons,ih];ring
    change mass _ * r=_
    rw [←e]
    unfold near
    rw [filterSum]
    congr 1;funext y
    simp [f,r,R.sym y.1 x.1]
  simp_rw [ex]
  rw [swapAdd]
  let a := (k:ℝ)*num R w (k+1)
  have z : add w (fun y => add w (fun x => f x y)) ≤
      add w (fun y => a*1+1*num R (near R w y) (k+1)) := by
    apply monoAdd ok
    intro p _
    have h := picked R ok (fun y => R.edge p.1 y.1) k
    simpa [f, star, a,near,ite_mul] using h
  apply le_trans z
  rw [lin w (fun _ => 1) (fun y => num R (near R w y) (k+1)),starOne]
  unfold a mass;push_cast;exact le_of_eq (by ring)

theorem lowT {w : Pop} (ok : OK w) (h : ℝ) :
    4*h*num R w 2-h^2*mass w ≤ mass w*num R w 2+3*num R w 3 := by
  have g : add w (fun p => (2*h)*num R (near R w p) 1+(-h^2)*1) ≤
      add w (fun p => mass (near R w p)*num R (near R w p) 1) := by
    apply monoAdd ok
    intro x _
    rw [num_one]; nlinarith [sq_nonneg (mass (near R w x)-h)]
  rw [lin w (fun p => num R (near R w p) 1) (fun _ => 1),starOne] at g
  have u := le_trans g (combined R ok 1)
  norm_num only [Nat.cast_one, show 1+1=2 by rfl,show 1+2=3 by rfl] at u
  unfold mass at u ⊢
  linarith only [u]

theorem lowQ {w : Pop} (ok : OK w) (h : ℝ) :
    12*h*num R w 3-2*h^2*num R w 2 ≤ 2*mass w*num R w 3+16*num R w 4 := by
  let f := fun j p => num R (near R w p) j
  have g : add w (fun p => (4*h)*f 2 p+(-h^2)*f 1 p) ≤
      add w (fun p => 1*(mass (near R w p)*f 2 p)+3*f 3 p) := by
    apply monoAdd ok
    intro x _
    unfold f
    rw [num_one,one_mul,neg_mul,←sub_eq_add_neg]
    exact lowT R (ok_near R ok x) h
  rw [lin w (f 2) (f 1),lin w (fun p => mass (near R w p)*f 2 p) (f 3)] at g
  unfold f at g
  rw [starOne,starOne,starOne] at g
  have u := combined R ok 2
  norm_num only [Nat.cast_ofNat,show 1+1=2 by rfl,show 2+1=3 by rfl,show 3+1=4 by rfl,show 2+2=4 by rfl] at g u
  linarith

theorem boundary {w : Pop} (ok : OK w) {s a : ℝ} (hs : 3≤s) (ha : 0≤a)
    (n : mass w=s*a) (e : num R w 2=choose2 s*a^2) :
    choose4 s*a^4 ≤ num R w 4 := by
  have t := lowT R ok (s*a-a)
  have q := lowQ R ok (s*a-2*a)
  rw [e,n] at t q
  unfold choose2 at t q
  have p := mul_nonneg (show 0≤10*s-24 by linarith) ha
  unfold choose4
  linarith only [q,mul_le_mul_of_nonneg_left t p]

end GP.Q
