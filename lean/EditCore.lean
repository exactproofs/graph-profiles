import Motion
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Layout
variable {n k W : Nat} {D : Layout n k W} {R S T : Relation} {x y : Nat}

theorem ndq (D : Layout n k W) : (D.u++D.q).Nodup := D.nd.sublist D.sub

theorem clear (cross : D.Cross R) :
    ∃ S, D.Accept S ∧ c S D.w 2+c R D.fix 2=c R D.w 2 ∧
       D.base S ≤ D.base R ∧ D.base R ≤ D.base S+c R D.fix 2*(7*n^k) := by
  have sub : D.fix.Sublist D.w := (List.take_sublist (4*bankSize W) D.u).trans D.subU
  have dis (i : Nat) (hi : i∈D.fix) : i∉D.q := by
    intro h
    have := cross.1 i (List.take_subset _ _ hi) i h
    rw [R.irr] at this;contradiction
  generalize he : c R D.fix 2 = b
  induction b generalizing R with
  | zero => exact ⟨R,⟨independentOfZero R _ he,cross⟩,by omega,by omega,by omega⟩
  | succ b ih =>
    have ze : c blank D.fix 2=0 := independentZero (R:=blank) (u:=D.fix) (fun _ _ _ _ => rfl) (by decide)
    obtain ⟨x,hx,y,hy,yes,_⟩ := witnessEdge R blank D.fix (by omega)
    have step := cutEdge yes
    have move := step.effect D.nd (sub.subset hx) (sub.subset hy)
    have drop := step.effect (D.nd.sublist sub) hx hy
    have down := D.effect step
    have keep (i j : Nat) (hj : j∈D.q) : R.edge i j=(setEdge R x y false).edge i j := by
      have nx : j≠x := fun eq => dis x hx (eq ▸ hj)
      have ny : j≠y := fun eq => dis y hy (eq ▸ hj)
      exact step.rest i j (by unfold pair;omega)
    have next : D.Cross (setEdge R x y false) :=
      ⟨fun i hi j hj => (keep i j hj).symm.trans (cross.1 i hi j hj),
        fun i hi j hj => (keep i j (List.mem_append.mpr (Or.inr hj))).symm.trans (cross.2 i hi j hj)⟩
    obtain ⟨S,ok,edges,d,up⟩ := ih next (by omega)
    rw [Nat.succ_mul]
    exact ⟨S,ok,by omega,by omega,by omega⟩

theorem reduce (ok : D.Accept R) (tar : D.Accept T)
    (b : Nat) (le : c T D.w 2+b ≤ c R D.w 2) :
    ∃ S, D.Accept S ∧ c S D.w 2+b=c R D.w 2 ∧ D.base S ≤ D.base R ∧
        D.base R ≤ D.base S+b*(7*n^k) := by
  induction b generalizing R with
  | zero => exact ⟨R,ok,by omega,by omega,by omega⟩
  | succ b ih =>
    obtain ⟨x,hx,y,hy,on,off⟩ := witnessEdge R T D.w (by omega)
    have step := cutEdge on
    have good := keepCut ok tar off step
    have loss := step.effect D.nd hx hy
    have t := D.effect step
    obtain ⟨S,g,ed,d,h⟩ := ih good (by omega)
    rw [Nat.succ_mul]
    exact ⟨S,g,by omega,by omega,by omega⟩

theorem increase (ok : D.Accept R) (tar : D.Accept T)
    (b : Nat) (le : c R D.w 2+b ≤ c T D.w 2) :
    ∃ S, D.Accept S ∧ c S D.w 2=c R D.w 2+b ∧ D.base R ≤ D.base S ∧
       D.base S ≤ D.base R+b*(7*n^k) := by
  induction b generalizing R with
  | zero => exact ⟨R,ok,by omega,by omega,by omega⟩
  | succ b ih =>
    obtain ⟨x,hx,y,hy,on,off⟩ := witnessEdge T R D.w (by omega)
    have step := putEdge (show x ≠ y by intro eq;rw [eq,T.irr] at on;contradiction) off
    have good := keepPut ok tar on step
    have gain := step.effect D.nd hx hy
    have t := D.effect step
    obtain ⟨S,g,ed,d,h⟩ := ih good (by omega)
    rw [Nat.succ_mul]
    exact ⟨S,g,by omega,by omega,by omega⟩

structure Feasible (D : Layout n k W) (E : Nat) : Prop where
  low : ∃ T, D.Accept T ∧ c T D.w 2+D.pay≤E
  high : ∃ T, D.Accept T ∧ E≤c T D.w 2+D.pay

theorem tune {E : Nat} (space : D.Feasible E) (cross : D.Cross R) :
    ∃ S, D.Accept S ∧ c S D.w 2+D.pay=E ∧
       D.base S ≤ D.base R+(E+c R D.fix 2-(c R D.w 2+D.pay))*(7*n^k) ∧
       D.base R ≤ D.base S+(c R D.fix 2+(c R D.w 2+D.pay-E))*(7*n^k) := by
  obtain ⟨A,ok,ed,d,u⟩ := clear cross
  by_cases need : c A D.w 2+D.pay≤E
  · obtain ⟨T,tar,h⟩ := space.high
    obtain ⟨S,g,e,l,s⟩ := increase ok tar (E-(c A D.w 2+D.pay)) (by omega)
    rw [show E+c R D.fix 2-(c R D.w 2+D.pay)=E-(c A D.w 2+D.pay) by omega,Nat.add_mul]
    exact ⟨S,g,by omega,by omega,by omega⟩
  · obtain ⟨T,tar,h⟩ := space.low
    obtain ⟨S,g,e,l,s⟩ := reduce ok tar (c A D.w 2+D.pay-E) (by omega)
    have := Nat.mul_le_mul_right (7*n^k) (show c A D.w 2+D.pay-E≤c R D.w 2+D.pay-E by omega)
    rw [Nat.add_mul]
    exact ⟨S,g,by omega,by omega,by omega⟩

end Layout
end GP.Digits.Next
