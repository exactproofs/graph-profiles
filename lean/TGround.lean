import TPlace
import TBatch
namespace GP.Digits.Tall
open GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


namespace Tower
variable {n k W : Nat} {D : Tower n k W} {R S T : Relation}

theorem plant {i a b : Nat} {u : Word} (h : D.Concrete)
    (s : Stage n i a b u) (ki : k≤ i) :
    ∃ S, D.Cross S ∧ level a b u ≤ c S D.w 2+aux k*n ∧
      c S D.w (k+2) ≤ elem (a::b::u) (k+2) := by
  obtain ⟨X,Y,sub,lx0,j,st⟩ := gather D.size s ki
  have lx : X.length=D.u.length := lx0.trans D.lu.symm
  have ly : Y.length=D.q.length := st.len.trans D.lq.symm
  obtain ⟨extras,p⟩ := detach sub
  have full : (extras++(X++Y)).length = n := by
    rw [←p.length_eq,colLength]
    change total id u+a+b=n
    have := s.sz;omega
  have al := D.sub.length_le
  rw [List.length_append] at al
  have len := full
  rw [List.length_append,List.length_append,lx,ly] at len
  have hn := D.mass
  let V := extras.drop (aux k) ++ (X++Y)
  have vl : V.length=D.w.length := by simp only [V,List.length_append,List.length_drop,lx,ly];omega
  have eq7 : extras.take (aux k) ++ V=extras++(X++Y) := by
    unfold V
    rw [← List.append_assoc,List.take_append_drop]
  have e7 : (extras.take (aux k)).length = aux k := by simp [Nat.min_eq_left (show aux k≤extras.length by omega)]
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
  have length : l≤n-aux k := by unfold l;omega
  have shape : D.w=segment l (n-aux k-l) ++ (D.u++D.q) := by
    rw [h.full,show D.u++D.q=desc l from h.tags,← descSplit,Nat.add_sub_of_le length]
  have hf' := hf
  rw [shape,List.map_append,List.map_append] at hf'
  unfold V at hf'
  have maps := (split hf' (by rw [List.length_map,segLen,List.length_drop]; unfold l;omega)).2
  obtain ⟨fx,fy⟩ := split maps (by rw [List.length_map,lx])
  let S := pull f (edges id)
  have cr : D.Cross S := by
    refine ⟨?_,st.pullback fy⟩
    intro i hi y hy
    exact j (f i) (fx ▸ List.mem_map.mpr ⟨i,hi,rfl⟩) (f y) (fy ▸ List.mem_map.mpr ⟨y,hy,rfl⟩)
  have ct (j : Nat) : c S D.w j=c (edges id) V j := by
    rw [← relabel S (edges id) f (fun _ _ => rfl),hf]
  have all (j : Nat) : c (edges id) (extras.take (aux k) ++ V) j=elem (a::b::u) j := by
    rw [eq7,← perm (edges id) p,colCount,elemPerm (List.Perm.swap a b u)]
  refine ⟨S,cr,?_,?_⟩
  · have cst := headCost (edges id) (extras.take (aux k)) V n (by rw [eq7,full];omega)
    rw [all,e7] at cst
    rw [ct];exact cst
  · rw [ct,← all]
    exact rightMono _ _ _ _

theorem noBase (ok : D.Cross R) (zero : c R D.w (k+2)=0) : D.base R=0 := by
  have pos := topPos D.size.large
  have uq : c R (D.u++D.q) (k+2)=0 := Nat.eq_zero_of_le_zero
    (by rw [← zero];exact Layout.subLe R D.sub _)
  have ul : 1 ≤ D.u.length := D.lu.symm ▸ pos
  have ql : 1 ≤ D.q.length := by rw [D.lq]; exact Nat.mul_pos D.size.ord pos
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
    have l := Layout.subLe R (D.subPre (W^j)) (k+1)
    unfold portion;omega

  have auxSum (m : Nat) : sum (D.portion R) m=0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [sum,ih,sub]
  unfold base baseline startGain
  rw [auxSum,a,b,zero]
end Tower
end GP.Digits.Tall
