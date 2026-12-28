import FiniteBridge
namespace GP.Minimum
open GP.Rows GP.Marked GP.Window
set_option maxHeartbeats 1900000
variable {G : Graph} {r t : ℕ} {R : GP.Relation} {u : Word}

theorem splitMark (h : book r t G) :
    ∃ (u v : Word) (S : Finset ℕ), (v++u).Perm G.w ∧ u.length = r ∧
      c G.rel u 2 = B u.length 2 ∧ u.toFinset = S ∧
      (∀ a ∈ v, a ∉ S) ∧ (common G S).card = t ∧
      ∀ a ∈ common G S, ∀ b ∈ common G S, G.rel.edge a b = false := by
  obtain ⟨S,sz,one,cl,ct,_,off⟩ := h
  obtain ⟨u,v,p,l,nd,ok⟩ := extract G.w S one
  have eq : u.toFinset = S := Finset.eq_of_subset_of_card_le
    (fun x hx => ok x (List.mem_toFinset.mp hx)) (by rw [List.toFinset_card_of_nodup nd,l])
  refine ⟨u,v,S,p,l.trans sz,fullEdges _ _ nd
    (fun x hx y hy => cl x (ok x hx) y (ok y hy)),eq,?_,ct,off⟩
  intro a ha e
  have f := (p.count_eq a).trans (one a e)
  rw [List.count_append] at f
  have := List.count_pos_iff.mpr ha
  have := List.count_pos_iff.mpr (List.mem_toFinset.mp (eq.symm ▸ e : a ∈ u.toFinset))
  omega

theorem completeC (e : c R u 2 = B u.length 2) (k : ℕ) : c R u k = B u.length k := by
  simpa using full R u e (fun _ => true) k

theorem atCapacity (h : book r t G) (sz : G.size = r+t) (k : ℕ) :
    clique G (k+1) = B r (k+1)+t*B r k := by
  obtain ⟨u,v,S,p,l,cl,eq,out,ct,off⟩ := splitMark h
  have sub : common G S ⊆ v.toFinset := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    rcases List.mem_append.mp (p.mem_iff.mpr (List.mem_toFinset.mp a)) with z|z
    · exact List.mem_toFinset.mpr z
    have := b x (eq ▸ List.mem_toFinset.mpr z)
    rw [Relation.irr] at this; contradiction
  have lv := p.length_eq.trans sz
  rw [List.length_append,l] at lv
  have e : common G S = v.toFinset := Finset.eq_of_subset_of_card_le sub
    ((List.toFinset_card_le _).trans (by omega))
  have ok (x) (hx : x ∈ v) : x ∈ common G S := by rw [e]; exact List.mem_toFinset.mpr hx
  have recu (w : Word) (hw : ∀ a ∈ w, a ∈ v) :
      c G.rel (w++u) (k+1) = B r (k+1)+w.length*B r k := by
    induction w with
    | nil => simp [completeC cl,l]
    | cons x w ih =>
      have mx := ok x (hw x (by simp))
      have left : w.filter (G.rel.edge x) = [] :=
        List.filter_eq_nil_iff.mpr (fun a ha => by
          rw [off x mx a (ok a (hw a (by simp [ha])))];decide)
      have right : u.filter (G.rel.edge x) = u :=
        List.filter_eq_self.mpr fun a ha => (Finset.mem_filter.mp mx).2 a (eq ▸ List.mem_toFinset.mpr ha)
      rw [List.cons_append,GP.Rows.cons,ih (fun a ha => hw a (by simp [ha])),List.filter_append,
        left,right,List.nil_append,completeC cl,l,List.length_cons,Nat.succ_mul,Nat.add_assoc]
  rw [clique,←perm G.rel p,recu v (fun _ h => h),show v.length=t by omega]

theorem noMark (h : book r 0 G) :
    ∃ u v : Word, (v++u).Perm G.w ∧ u.length = r ∧ c G.rel u 2 = B u.length 2 ∧
      ∀ x ∈ v, (u.filter (G.rel.edge x)).length < r := by
  obtain ⟨u,v,S,p,l,cl,eq,_,ct,_⟩ := splitMark h
  refine ⟨u,v,p,l,cl,?_⟩
  intro x hx
  by_contra! h
  have e := (List.filter_sublist (p:=G.rel.edge x) (l:=u)).eq_of_length
    (le_antisymm (List.length_filter_le ..) (by omega))
  have mem : x ∈ common G S := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (p.mem_iff.mp (List.mem_append_left _ hx)),
      fun _ hy => List.filter_eq_self.mp e _ (List.mem_toFinset.mp (eq.symm ▸ hy))⟩
  rw [Finset.card_eq_zero.mp ct] at mem
  simp at mem
end GP.Minimum
