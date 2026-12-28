import AtCapacity
import ListModels
namespace GP.Minimum
open GP.Rows GP.Marked GP.Window
set_option maxHeartbeats 2300000
variable {R S : GP.Relation} {u v : Word} {x y : ℕ}

theorem large (h : 0 < c R u x) : x ≤ u.length := by
  by_contra! e
  have := (cap R u x).trans_eq (small e)
  omega

theorem maximal (h : 0 < c R u u.length) : c R u 2 = B u.length 2 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons,GP.Rows.cons] at h
    have := cap R u (u.length+1)
    rw [GP.Rows.small (by omega)] at this
    have e := (List.filter_sublist (p:=R.edge a) (l:=u)).eq_of_length
      (le_antisymm (List.length_filter_le ..) (large (by omega : 0 < c R (u.filter (R.edge a)) u.length)))
    rw [e] at h
    rw [edgeCons,e,ih (by omega),List.length_cons,pas2]

theorem oneOut (k : ℕ) (len : u.length = k+1) (pos : 0 < c R u k) :
    ∃ (a : ℕ) (l : Word), (a::l).Perm u ∧ c R l 2 = B l.length 2 := by
  induction k generalizing u with
  | zero =>
    rcases u with _|⟨a,_|⟨_,_⟩⟩ <;> simp at len
    exact ⟨a,[],List.Perm.refl _,rfl⟩
  | succ k ih =>
    cases u with
    | nil => contradiction
    | cons a u =>
      rw [List.length_cons] at len
      have lu : u.length = k+1 := by omega
      rw [GP.Rows.cons] at pos
      by_cases h : 0 < c R u (k+1)
      · exact ⟨a,u,List.Perm.refl _,maximal (by rwa [lu])⟩
      have p : 0 < c R (u.filter (R.edge a)) k := by omega
      have l := large p
      by_cases eq : (u.filter (R.edge a)).length = u.length
      · have all := (List.filter_sublist _).eq_of_length eq
        rw [all] at p
        obtain ⟨b,v,pe,cl⟩ := ih lu p
        have av : v.filter (R.edge a) = v := List.filter_eq_self.mpr fun x hx =>
          List.filter_eq_self.mp all _ (pe.mem_iff.mp (by simp [hx]))
        exact ⟨b,a::v,(List.Perm.swap a b v).trans (pe.cons _),
          by rw [edgeCons,av,cl,List.length_cons,pas2]⟩
      have := List.length_filter_le (R.edge a) u
      have ll : (u.filter (R.edge a)).length = k := by omega
      have pe := (List.perm_append_comm.trans (List.filter_append_perm (R.edge a) u))
      have lb := pe.length_eq
      rw [List.length_append] at lb
      have cl := maximal (R:=R) (u:=u.filter (R.edge a)) (by rwa [ll])
      have av : (u.filter (R.edge a)).filter (R.edge a) = u.filter (R.edge a) :=
        List.filter_eq_self.mpr fun _ hx => (List.mem_filter.mp hx).2
      generalize u.filter (fun x => !R.edge a x) = w at pe lb
      rcases w with _|⟨b,_|⟨_,_⟩⟩ <;> simp only [List.length_cons,List.length_nil] at lb <;> try omega
      exact ⟨b,a::(u.filter (R.edge a)),(List.Perm.swap a b _).trans (pe.cons _),
        by rw [edgeCons,av,cl,List.length_cons,pas2]⟩

theorem addRow (m : u.map (R.edge x) = v.map (S.edge y))
    (e : table R u = table S v) : table R (x::u) = table S (y::v) := by
  simp only [table,List.map_cons,List.cons.injEq,R.irr,S.irr,m]
  refine ⟨True.intro,?_⟩
  have t {a b : Word} (h : a.map (R.edge x) = b.map (S.edge y))
      (q : a.map (fun z => u.map (R.edge z)) = b.map (fun z => v.map (S.edge z))) :
      a.map (fun z => R.edge z x :: u.map (R.edge z)) =
        b.map (fun z => S.edge z y :: v.map (S.edge z)) := by
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons d a ih =>
      cases b with
      | nil => contradiction
      | cons f b =>
        simp only [List.map_cons,List.cons.injEq] at h q ⊢
        exact ⟨⟨by rw [R.sym,S.sym,h.1],q.1⟩,ih h.2 q.2⟩
  exact t m e

theorem constantRow (l : Word) (f : ℕ → Bool) (a : Bool) (h : ∀ i ∈ l, f i = a) :
    l.map f = List.replicate l.length a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,h x (by simp),ih (fun i hi => h i (by simp [hi])),List.length_cons,List.replicate_succ]

theorem peel (a : c R (x::u) 2 = B (x::u).length 2) :
    u.map (R.edge x) = List.replicate u.length true ∧ c R u 2 = B u.length 2 := by
  rw [edgeCons,List.length_cons,pas2] at a
  have := cap R u 2
  have := List.length_filter_le (R.edge x) u
  exact ⟨constantRow u (R.edge x) true (List.filter_eq_self.mp ((List.filter_sublist _).eq_of_length (by omega))),by omega⟩

theorem completeEq (l : u.length = v.length) (a : c R u 2 = B u.length 2)
    (b : c S v 2 = B v.length 2) : table R u = table S v := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | contradiction
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      have e := Nat.succ.inj l
      exact addRow (by rw [(peel a).1,(peel b).1,e]) (ih e (peel a).2 (peel b).2)

def sortBy (u : Word) (p : ℕ → Bool) := u.filter p ++ u.filter (fun x => !p x)
theorem sorted (u : Word) (p : ℕ → Bool) : (sortBy u p).map p =
    List.replicate (u.filter p).length true ++ List.replicate (u.length-(u.filter p).length) false := by
  have l := (List.filter_append_perm p u).length_eq
  rw [List.length_append] at l
  rw [sortBy,List.map_append,constantRow _ _ true (fun _ hx => (List.mem_filter.mp hx).2),
    constantRow _ _ false (fun _ hx => by simpa using (List.mem_filter.mp hx).2),
    show (u.filter fun x => !p x).length = u.length-(u.filter p).length by omega]

theorem sameAlmost {G H : Graph} {k : ℕ} (a : G.size=k+1) (b : H.size=k+1)
    (p : 0 < clique G k) (q : 0 < clique H k) (e : clique G 2 = clique H 2) : G.Iso H := by
  obtain ⟨x,u,pu,cu⟩ := oneOut k a p
  obtain ⟨y,v,pv,cv⟩ := oneOut k b q
  have l := (pu.length_eq.trans a).trans (pv.length_eq.trans b).symm
  have ll := Nat.succ.inj l
  rw [clique,clique,←perm _ pu,←perm _ pv,edgeCons,edgeCons,cu,cv,ll] at e
  have pe := List.filter_append_perm (G.rel.edge x) u
  have pf := List.filter_append_perm (H.rel.edge y) v
  have eq : table G.rel (x::sortBy u (G.rel.edge x)) = table H.rel (y::sortBy v (H.rel.edge y)) := by
    apply addRow
    · rw [sorted,sorted,ll,Nat.add_left_cancel e]
    apply completeEq (pe.length_eq.trans (ll.trans pf.length_eq.symm))
    · exact (perm _ pe _).trans (cu.trans (congrArg (fun n => B n 2) pe.length_eq.symm))
    · exact (perm _ pf _).trans (cv.trans (congrArg (fun n => B n 2) pf.length_eq.symm))
  exact iso ⟨_,(pe.cons _).trans pu,eq⟩ ⟨_,(pf.cons _).trans pv,rfl⟩
end GP.Minimum
namespace GP.Minimum
open GP.Rows GP.Marked GP.Window
theorem bookPositive {G : Graph} {r : ℕ} (h : book r 1 G) : 0 < clique G (r+1) := by
  obtain ⟨u,v,S,p,l,cl,eq,_,ct,_⟩ := splitMark h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (ct.symm ▸ Nat.zero_lt_one : 0 < (common G S).card)
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
  have xv : x ∈ v := by
    rcases List.mem_append.mp (p.mem_iff.mpr (List.mem_toFinset.mp a)) with z|z
    · exact z
    have := b x (eq ▸ List.mem_toFinset.mpr z)
    rw [Relation.irr] at this; contradiction
  have pe : (v.erase x ++ x::u).Perm G.w :=
    (List.perm_middle.trans ((List.perm_cons_erase xv).symm.append_right u)).trans p
  have e := rightMono G.rel (v.erase x) (x::u) (r+1)
  have f : u.filter (G.rel.edge x) = u := List.filter_eq_self.mpr (fun y hy => b y (eq ▸ List.mem_toFinset.mpr hy))
  rw [perm G.rel pe,GP.Rows.cons,f,completeC cl r,l,diag] at e
  exact Nat.lt_of_lt_of_le (by omega) e
end GP.Minimum
