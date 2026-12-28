import Batch
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Layout
variable {n k W : Nat} {D : Layout n k W} {R S T : Relation} {x y : Nat}

theorem plant {i a b : Nat} {u : Word} (h : D.Concrete)
    (s : Stage n i a b u) (ki : k≤i) :
    ∃ S, D.Cross S ∧ level a b u ≤ c S D.w 2+7*n ∧
      c S D.w (k+2) ≤ elem (a::b::u) (k+2) := by
  obtain ⟨x,y,z,eq,xy,yz,tx,ty,tz⟩ := batches h.balance s ki
  let X := x.take D.u.length
  let Y := y.take D.v.length
  let Z := z.take D.z.length
  have lx : X.length=D.u.length := by simp [X,D.lu,Nat.min_eq_left tx]
  have ly : Y.length=D.v.length := by simp [Y,D.lv,Nat.min_eq_left ty]
  have lz : Z.length=D.z.length := by simp [Z,D.lz,Nat.min_eq_left tz]
  have sub : (X++(Y++Z)).Sublist (colours (a::b::u)) := by
    rw [eq]
    exact (List.take_sublist _ _).append ((List.take_sublist _ _).append (List.take_sublist _ _))
  obtain ⟨extras,p⟩ := detach sub
  have full : (extras++(X++(Y++Z))).length = n := by
    rw [← p.length_eq,colLength,s.mass]
  have al := D.sub.length_le
  rw [List.length_append,List.length_append] at al
  have len := full
  rw [List.length_append,List.length_append,List.length_append,lx,ly,lz] at len
  have hn := D.mass
  let V := extras.drop 7 ++ (X++(Y++Z))
  have vl : V.length=D.w.length := by simp only [V,List.length_append,List.length_drop,lx,ly,lz];omega
  have eq7 : extras.take 7 ++ V=extras++(X++(Y++Z)) := by
    unfold V
    rw [← List.append_assoc,List.take_append_drop]
  have e7 : (extras.take 7).length = 7 := by simp [Nat.min_eq_left (show 7≤extras.length by omega)]
  obtain ⟨f,hf⟩ := matchLabels D.w V D.nd vl.symm
  have split {a b d e : Word} (eq : a++b=d++e) (len : a.length=d.length) : a=d ∧ b=e := by
    have l := congrArg (List.take a.length) eq
    have r := congrArg (List.drop a.length) eq
    rw [List.take_append_of_le_length (by omega : a.length ≤ a.length),
      List.take_append_of_le_length (by omega : a.length ≤ d.length),len] at l
    rw [List.drop_append_of_le_length (by omega : a.length ≤ a.length),
      List.drop_append_of_le_length (by omega : a.length ≤ d.length),len] at r
    have d1 : a.take d.length=a := by rw [← len];simp
    have d2 : a.drop d.length=[] := by rw [← len];simp
    simp [d1,d2] at l r
    exact ⟨l,r⟩

  let l := D.u.length+D.q.length
  have length : l≤n-7 := by
    have := D.sub.length_le
    rw [List.length_append] at this
    unfold l q
    omega
  have shape : D.w=segment l (n-7-l) ++ (D.u++(D.v++D.z)) := by
    rw [h.full,show D.u++(D.v++D.z)=desc l from h.held,← descSplit,
      Nat.add_sub_of_le length]
  have hf' := hf
  rw [shape,List.map_append,List.map_append,List.map_append] at hf'
  unfold V at hf'
  have maps := (split hf' (by rw [List.length_map,segLen,List.length_drop]
                              unfold l q
                              rw [List.length_append]
                              omega)).2
  obtain ⟨fx,ft⟩ := split maps (by rw [List.length_map,lx])
  obtain ⟨fy,fz⟩ := split ft (by rw [List.length_map,ly])
  let S := pull f (edges id)
  have link (o : Word) (r : Word) (fe : o.map f = r) (j : Nat) (hj : j∈o) : f j∈r :=
    fe ▸ List.mem_map.mpr ⟨j,hj,rfl⟩
  have cr : D.Cross S := by
    constructor
    · intro j hj l hl
      apply xy _ (List.take_subset _ _ (link _ _ fx j hj))
      rcases List.mem_append.mp hl with ha|ha
      · exact List.mem_append.mpr (Or.inl (List.take_subset _ _ (link _ _ fy l ha)))
      · exact List.mem_append.mpr (Or.inr (List.take_subset _ _ (link _ _ fz l ha)))
    · intro j hj l hl
      exact yz _ (List.take_subset _ _ (link _ _ fy j hj)) _ (List.take_subset _ _ (link _ _ fz l hl))
  have ct (j : Nat) : c S D.w j=c (edges id) V j := by
    rw [← relabel S (edges id) f (fun _ _ => rfl),hf]
  have all (j : Nat) : c (edges id) (extras.take 7 ++ V) j=elem (a::b::u) j := by
    rw [eq7,← perm (edges id) p,colCount]
  refine ⟨S,cr,?_,?_⟩
  · have cst := headCost (edges id) (extras.take 7) V n (by rw [eq7,full];omega)
    rw [all,e7] at cst
    rw [ct];exact cst
  · rw [ct,← all]
    exact rightMono _ _ _ _

theorem subLe {u v : Word} (R : Relation) (s : u.Sublist v) (j : Nat) :
    c R u j ≤ c R v j := by
  obtain ⟨l,h⟩ := detach s
  rw [perm R h]
  exact rightMono _ _ _ _

theorem noBase (ok : D.Cross R) (zero : c R D.w (k+2)=0) : D.base R=0 := by
  have pos := sidePos D.large
  have uq : c R (D.u++D.q) (k+2)=0 := Nat.eq_zero_of_le_zero
    (by rw [← zero];exact subLe R D.sub _)
  have ul : 1 ≤ D.u.length := D.lu.symm ▸ pos
  have ql : 1 ≤ D.q.length := by unfold q;rw [List.length_append,D.lv];omega
  have a : c R D.q (k+1)=0 := by
    have := GP.Rows.mixed ok.1 (k:=k+1) (by omega)
    rw [uq] at this
    have := Nat.mul_le_mul_right (c R D.q (k+1)) ul
    omega
  have b : c R D.u (k+1)=0 := by
    have j : Joined R D.q D.u := fun i hi l hl => (R.sym i l).trans (ok.1 l hl i hi)
    have h := GP.Rows.mixed j (k:=k+1) (by omega)
    rw [perm R List.perm_append_comm,uq] at h
    have := Nat.mul_le_mul_right (c R D.u (k+1)) ql
    omega
  have sub (j : Nat) : D.portion R j=0 := by
    have l := subLe R (D.subPre (W^j)) (k+1)
    unfold portion;omega
  unfold base baseline startGain
  rw [sub,sub,sub,sub,a,b,zero]


end Layout
end GP.Digits.Next
