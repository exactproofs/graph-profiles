import Connect
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


variable {R S T : Relation} {w u v : Word} {x y t : Nat}

theorem independentOfZero (R : Relation) (u : Word) (h : c R u 2=0) :
    Independent R u := by
  induction u with
  | nil => simp [Independent]
  | cons x u ih =>
    rw [edgeCons] at h
    have hu := ih (by omega)
    have emp : u.filter (R.edge x)=[] := List.eq_nil_of_length_eq_zero (by omega)
    have iso (y : Nat) (hy : y ∈ u) : R.edge x y=false := by
      have hh := List.filter_eq_nil_iff.mp emp y hy
      cases a : R.edge x y with
      | false => rfl
      | true => exact False.elim (hh a)
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl|a' <;> rcases List.mem_cons.mp hb with rfl|b'
    · exact R.irr _
    · exact iso b b'
    · rw [R.sym];exact iso a a'
    · exact hu a a' b b'

/-- Remove exactly the internal edges of u. -/
theorem clearPart (lab : Labels w u v t) (join : Joined R u v) :
    ∃ S : Relation, Allowed S u v ∧ c S w 2+c R u 2=c R w 2 ∧
       c S w 3 ≤ c R w 3 ∧ c R w 3 ≤ c S w 3+c R u 2*w.length ∧ c S v 2 ≤ c R v 2 := by
  have subu := (List.sublist_append_left u v).trans lab.sub
  have subv := (List.sublist_append_right u v).trans lab.sub
  have dis (i : Nat) (hi : i∈u) : i∉v := fun hh => by
    have := join i hi i hh
    rw [R.irr] at this;contradiction
  generalize he : c R u 2 = k
  induction k generalizing R with
  | zero => exact ⟨R,⟨independentOfZero R u he,join⟩,by omega,by omega,by omega,by omega⟩
  | succ k ih =>
    let Z : Relation := ⟨fun _ _ => false,fun _ _ => rfl,fun _ => rfl⟩
    have z : c Z u 2=0 := independentZero (R:=Z) (u:=u) (fun _ _ _ _ => rfl) (by decide)
    obtain ⟨x,hx,y,hy,yes,_⟩ := witnessEdge R Z u (by omega)
    have step := cutEdge yes
    have move := step.effect lab.nd (subu.subset hx) (subu.subset hy)
    have drop := step.effect (lab.nd.sublist subu) hx hy
    have no := step.onSub (lab.nd.sublist subv)
    have next : Joined (setEdge R x y false) u v := by
      intro i hi j hj
      have nx : j≠x := fun eq => dis x hx (eq ▸ hj)
      have ny : j≠y := fun eq => dis y hy (eq ▸ hj)
      exact (step.rest i j (by unfold pair;omega)).symm.trans (join i hi j hj)
    obtain ⟨S,ok,edges,down,up,le⟩ := ih next (by omega)
    rw [Nat.succ_mul]
    exact ⟨S,ok,by omega,by omega,by omega,by omega⟩

/-- Move a core to a prescribed edge total by monotone edits directed
    toward an extremal admissible core. -/
theorem trim (lab : Labels w u v t) (ok : Allowed R u v) (tar : Allowed T u v)
    (k : Nat) (le : c T w 2+k ≤ c R w 2) :
    ∃ S : Relation, Allowed S u v ∧ c S w 2+k=c R w 2 ∧ c S w 3 ≤ c R w 3 ∧
      c R w 3 ≤ c S w 3+k*w.length ∧ c S v 2 ≤ c R v 2 := by
  induction k generalizing R with
  | zero => exact ⟨R,ok,by omega,by omega,by omega,by omega⟩
  | succ k ih =>
    obtain ⟨x,hx,y,hy,on,off⟩ := witnessEdge R T w (by omega)
    have step := cutEdge on
    have okS := allowedCut ok tar off step
    have loss := step.effect lab.nd hx hy
    have l := step.onSub (lab.nd.sublist ((List.sublist_append_right u v).trans lab.sub))
    obtain ⟨S,ok,ed,d,h,v⟩ := ih okS (by omega)
    rw [Nat.succ_mul]
    exact ⟨S,ok,by omega,by omega,by omega,by omega⟩

theorem expand (lab : Labels w u v t) (ok : Allowed R u v) (tar : Allowed T u v)
    (k : Nat) (le : c R w 2+k ≤ c T w 2) :
    ∃ S : Relation, Allowed S u v ∧ c S w 2=c R w 2+k ∧ c R w 3 ≤ c S w 3 ∧
      c S w 3 ≤ c R w 3+k*w.length := by
  induction k generalizing R with
  | zero => exact ⟨R,ok,by omega,by omega,by omega⟩
  | succ k ih =>
    obtain ⟨x,hx,y,hy,on,off⟩ := witnessEdge T R w (by omega)
    have step := putEdge (show x ≠ y by intro eq;rw [eq,T.irr] at on;contradiction) off
    have okS := allowedPut ok tar on step
    have gain := step.effect lab.nd hx hy
    obtain ⟨S,ok,ed,d,h⟩ := ih okS (by omega)
    rw [Nat.succ_mul]
    exact ⟨S,ok,by omega,by omega,by omega⟩

structure Space (w u v : Word) (m : Nat) : Prop where
  lower : ∃ T : Relation, Allowed T u v ∧ c T w 2 ≤ m
  upper : ∃ T : Relation, Allowed T u v ∧ m ≤ c T w 2

theorem adjust {m : Nat} (lab : Labels w u v t) (space : Space w u v m) (ok : Allowed R u v) :
    ∃ S : Relation, Allowed S u v ∧ c S w 2=m ∧
       c S w 3 ≤ c R w 3+(m-c R w 2)*w.length ∧
       c R w 3 ≤ c S w 3+(c R w 2-m)*w.length := by
  by_cases h : m ≤ c R w 2
  · obtain ⟨T,tar,tl⟩ := space.lower
    obtain ⟨S,good,ed,d,h,_⟩ := trim lab ok tar (c R w 2-m) (by omega)
    exact ⟨S,good,by omega,by omega,h⟩
  · obtain ⟨T,tar,tl⟩ := space.upper
    obtain ⟨S,good,ed,d,h⟩ := expand lab ok tar (m-c R w 2) (by omega)
    exact ⟨S,good,by omega,h,by omega⟩

end GP.Digits
