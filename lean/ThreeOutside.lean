import AtCapacity
namespace GP.Minimum
open GP.Rows GP.Marked GP.Window
set_option maxHeartbeats 2600000
variable {G : Graph} {r : ℕ}

theorem obstruction12 (h : book r 0 G) (t : ℕ) (ht : t=1 ∨ t=2)
    (sz : G.size=r+t) (e : clique G 2 = B r 2 + t*B r 1) : False := by
  obtain ⟨u,v,p,l,cl,miss⟩ := noMark h
  have lv := p.length_eq.trans sz
  rw [List.length_append,l] at lv
  rw [clique,←perm _ p,b1] at e
  rcases v with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at lv <;> try omega
  · have := miss x (by simp)
    rw [List.cons_append,List.nil_append,edgeCons,cl,l] at e
    rw [show t=1 by omega] at e
    omega
  have := miss x (by simp)
  have := miss y (by simp)
  rw [show t=2 by omega,List.cons_append,List.cons_append,List.nil_append,
    edgeCons,edgeCons,cl,l,List.filter_cons] at e
  split at e <;> (try simp only [List.length_cons] at e) <;> omega

theorem overlap (u : Word) (p q : ℕ → Bool) (k : ℕ)
    (a : (u.filter p).length = k) (b : (u.filter q).length = k) :
    ((u.filter p).filter q).length ≤ k ∧
    (((u.filter p).filter q).length = k ↔ u.filter p = u.filter q) := by
  refine ⟨(List.length_filter_le ..).trans_eq a,?_⟩
  have sw : (u.filter p).filter q = (u.filter q).filter p := by
    simp only [List.filter_filter,Bool.and_comm]
  constructor
  · intro l
    exact ((List.filter_sublist (p:=q) (l:=u.filter p)).eq_of_length (l.trans a.symm)).symm.trans
      (sw.trans ((List.filter_sublist _).eq_of_length (sw.symm ▸ l.trans b.symm)))
  intro e
  rw [e,List.filter_eq_self.mpr (fun x hx => (List.mem_filter.mp hx).2),b]

theorem obstruction3 (h : book r 0 G) (sz : G.size=r+3)
    (e : clique G 2 = B r 2 + 3*B r 1) (t : clique G 3 = B r 3 + 3*B r 2) : False := by
  obtain ⟨u,v,p,l,cl,miss⟩ := noMark h
  have lv := p.length_eq.trans sz
  rw [List.length_append,l] at lv
  rcases v with _|⟨x,_|⟨y,_|⟨z,_|⟨_,_⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at lv <;> try omega
  have a := miss x (by simp)
  have b := miss y (by simp)
  have d := miss z (by simp)
  rw [clique,←perm _ p,b1,List.cons_append,List.cons_append,List.cons_append,List.nil_append,edgeCons,edgeCons,edgeCons,cl,l] at e
  simp only [List.filter_cons] at e
  have f : G.rel.edge x y = true ∧ G.rel.edge x z = true ∧ G.rel.edge y z = true ∧
      (u.filter (G.rel.edge x)).length = r-1 ∧ (u.filter (G.rel.edge y)).length = r-1 ∧
      (u.filter (G.rel.edge z)).length = r-1 := by
    cases ex : G.rel.edge x y <;> cases ey : G.rel.edge x z <;> cases ez : G.rel.edge y z <;>
      simp [ex,ey,ez] at e ⊢ <;> omega
  obtain ⟨xy,xz,yz,ax,ay,az⟩ := f
  have o1 := overlap _ _ _ _ ax ay
  have o2 := overlap _ _ _ _ ax az
  have o3 := overlap _ _ _ _ ay az
  have b2 := pas2 (r-1)
  rw [Nat.sub_add_cancel (by omega)] at b2
  rw [clique,←perm _ p,List.cons_append,List.cons_append,List.cons_append,List.nil_append,
    GP.Rows.cons _ x _ 2,GP.Rows.cons _ y _ 2,GP.Rows.cons _ z _ 2,completeC cl,l] at t
  simp only [List.filter_cons,xy,xz,yz,if_true,edgeCons,List.length_cons,full _ _ cl,ax,ay,az] at t
  rw [show (2+1 : ℕ) = 3 by decide] at t
  rw [Nat.add_assoc (B r 3),Nat.add_assoc (B r 3),Nat.add_left_cancel_iff] at t
  clear e
  obtain ⟨l1,i1⟩ := o1
  obtain ⟨l2,i2⟩ := o2
  obtain ⟨l3,i3⟩ := o3
  have dis : ((u.filter (G.rel.edge x)).filter (G.rel.edge y)).length = r-1 ∧
      ((u.filter (G.rel.edge x)).filter (G.rel.edge z)).length = r-1 ∨
      ((u.filter (G.rel.edge x)).filter (G.rel.edge y)).length = r-1 ∧
      ((u.filter (G.rel.edge y)).filter (G.rel.edge z)).length = r-1 ∨
      ((u.filter (G.rel.edge x)).filter (G.rel.edge z)).length = r-1 ∧
      ((u.filter (G.rel.edge y)).filter (G.rel.edge z)).length = r-1 := by omega
  rw [i1,i2,i3] at dis
  have all : u.filter (G.rel.edge x) = u.filter (G.rel.edge y) ∧
      u.filter (G.rel.edge y) = u.filter (G.rel.edge z) := by
    rcases dis with ⟨q,s⟩|⟨q,s⟩|⟨q,s⟩
    · exact ⟨q,q.symm.trans s⟩
    · exact ⟨q,s⟩
    exact ⟨q.trans s.symm,s⟩
  have := i1.mpr all.1
  have := i2.mpr (all.1.trans all.2)
  have := i3.mpr all.2
  omega
end GP.Minimum
