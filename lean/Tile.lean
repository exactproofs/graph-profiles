import Fans
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000

open RowBounds.Digits hiding rectangle digits
variable {x y l e : Nat}

theorem leftFree (x e a : Nat) (h : a ≤ x) :
    Independent (edges (rectangle x e)) (desc a) := by
  intro i hi j hj
  have p := (descMem _ _).mp hi
  have q := (descMem _ _).mp hj
  simp [edges,rectangle,show i<x by omega,show j<x by omega]

theorem rightFree (x e b : Nat) :
    Independent (edges (rectangle x e)) (segment x b) := by
  intro i hi j hj
  have p := (segMem _ _ _).mp hi
  have q := (segMem _ _ _).mp hj
  simp [edges,rectangle,show ¬i<x by omega,show ¬j<x by omega]
  split <;> omega

theorem fanStep (x y l e : Nat) (hx : l ≤ x) (hy : l ≤ y) (he : l*x ≤ e)
    (a b : Nat) (ha : a ≤ l) (hb : b ≤ l)
    {h f v : Nat} (old : Fans (edges (rectangle x e)) (desc (x+y)) h f v) :
    Fans (edges (rectangle x e)) (desc (x+y)) (h+1) (f+(a+b)) (v+a*b) := by
  let R := edges (rectangle x e)
  have joined : Joined R (segment x b) (desc a) := by
    intro i hi j hj
    have pi := (segMem _ _ _).mp hi
    have pj := (descMem _ _).mp hj
    have hh := Nat.mul_le_mul_right x (show (i-x)+1 ≤ l by omega)
    rw [Nat.succ_mul] at hh
    simp [R,edges,rectangle,show ¬i<j by omega,show j<i by omega,show ¬i<x by omega,
      show j<x by omega,show j<e-(i-x)*x by omega]
    omega
  have z := leftFree x e a (by omega)
  have lin := linearCount (rightFree x e b) joined
  have flat (j : Nat) (hj : 3 ≤ j) : c R (segment x b ++ desc a) j = 0 := by
    match j with
    | 0 | 1 => omega
    | k+2 =>
      rw [lin (k+1),independentZero z (by omega),independentZero z (by omega),Nat.mul_zero]
  have add := Fans.add (select x y a b (by omega) (by omega)) flat old
  have eq : c R (segment x b ++ desc a) 2 = a*b := by
    rw [lin 1,independentZero z (by omega),c1,descLen,segLen,Nat.zero_add,Nat.mul_comm]
  rw [eq,List.length_append,segLen,descLen,Nat.add_comm b a] at add
  exact add

theorem fanBlock (x y l e : Nat) (hx : l ≤ x) (hy : l ≤ y) (he : l*x ≤ e) (z : Nat) :
    Fans (edges (rectangle x e)) (desc (x+y)) z (2*l*z) (l*l*z) := by
  induction z with
  | zero => simp only [Nat.mul_zero]; exact .nil
  | succ z ih =>
    have step := fanStep x y l e hx hy he l l (by omega) (by omega) ih
    rw [Nat.mul_succ,Nat.mul_succ,show 2*l=l+l by omega]
    rw [show 2*l=l+l by omega] at step
    exact step

/-- Fixed-order, fixed-size realization of any requested triangle count
    with no clique of order four or larger. -/
theorem tile (x y l e q : Nat) (pos : 0<l) (hx : l ≤ x) (hy : l ≤ y)
    (he : l*x ≤ e) (cap : e ≤ y*x) :
    ∃ G : Graph, G.size = x+y+helpers l q ∧ c G.rel G.w 2 = e+spokes l q ∧
       c G.rel G.w 3 = q ∧ ∀ j, 4 ≤ j → c G.rel G.w j = 0 := by
  obtain ⟨hl,hu,hq⟩ := RowBounds.Digits.digits l q pos
  have h := fanBlock x y l e hx hy he (blocks l q)
  have a := fanStep x y l e hx hy he (leftDigit l q) l (by omega) (by omega) h
  have b := fanStep x y l e hx hy he (unitDigit l q) 1 (by omega) (by omega) a
  obtain ⟨S,p,sz,_,_,ed,tr,rest⟩ := b.build
  obtain ⟨edgesCount,empty⟩ := rectangleCount x y e
  rw [Nat.min_eq_left cap] at edgesCount
  rw [empty 3 (by decide),Nat.zero_add,Nat.mul_comm (leftDigit l q),Nat.mul_one] at tr
  rw [edgesCount] at ed
  refine ⟨⟨S,p++desc (x+y)⟩,?_,?_,tr.trans hq.symm,?_⟩
  · simp only [Graph.size,List.length_append,descLen,sz,helpers]; omega
  · unfold spokes; simpa only [Nat.add_assoc] using ed
  · intro j hj
    exact (rest j hj).trans (empty j (by omega))

end GP.Digits
