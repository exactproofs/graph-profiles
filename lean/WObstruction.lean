import WBlock
namespace GP.Window
open GP.Rows GP.Marked
open scoped Classical
set_option maxHeartbeats 1300000
variable {n m d r T : ℕ}

theorem extract (w : Word) (S : Finset ℕ) (one : ∀ a ∈ S, w.count a = 1) :
    ∃ u v : Word, (v++u).Perm w ∧ u.length = S.card ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ S := by
  let f := fun a => decide (a ∈ S)
  let u := w.filter f
  have mem (a : ℕ) : a ∈ u ↔ a ∈ S := by
    simp only [u,List.mem_filter,f,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.count_pos_iff.mp (by rw [one a h]; decide),h⟩⟩
  have nd : u.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro x
    by_cases h : x ∈ S
    · exact (List.filter_sublist (p:=f) (l:=w)).count_le x |>.trans (one x h).le
    rw [List.count_eq_zero_of_not_mem (mt (mem x).mp h)]; decide
  have eq : u.toFinset = S := by ext a; simp [mem a]
  exact ⟨u,_,List.perm_append_comm.trans (List.filter_append_perm f w),
    (List.toFinset_card_of_nodup nd).symm.trans (congrArg _ eq),nd,fun x => (mem x).mp⟩

theorem fullEdges (R : GP.Relation) (u : Word) (nd : u.Nodup)
    (cl : ∀ a ∈ u, ∀ b ∈ u, a≠b → R.edge a b = true) : c R u 2 = B u.length 2 := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨ne,dn⟩ := List.nodup_cons.mp nd
    have e : u.filter (R.edge x) = u := List.filter_eq_self.mpr fun b hb =>
      cl x (by simp) b (by simp [hb]) (fun p => ne (p.symm ▸ hb))
    rw [edgeCons,e,List.length_cons,pas2,ih dn (fun a ha b hb => cl a (by simp [ha]) b (by simp [hb]))]

theorem missing (R : GP.Relation) (v u : Word) (off : Independent R u) :
    c R (v++u) 2 + B u.length 2 ≤ B (v++u).length 2 := by
  induction v with
  | nil => rw [List.nil_append,independentZero off (by decide : 0<1),zero_add]
  | cons x v ih =>
    rw [List.cons_append,edgeCons,List.length_cons,pas2]
    have := List.length_filter_le (R.edge x) (v++u)
    omega

theorem obstruction {G : Graph} (h : book r T G) :
    B r 2 ≤ c G.rel G.w 2 ∧ c G.rel G.w 2 + B T 2 ≤ B G.size 2 ∧ r≤G.size ∧ T≤G.size := by
  obtain ⟨S,sz,one,cl,ct,single,off⟩ := h
  obtain ⟨u,v,p,l,nd,ok⟩ := extract G.w S one
  obtain ⟨a,b,q,k,_,yes⟩ := extract G.w _ single
  have h1 := rightMono G.rel v u 2
  rw [perm G.rel p,fullEdges _ _ nd (fun x hx y hy => cl x (ok x hx) y (ok y hy)),l,sz] at h1
  have h2 := missing G.rel b a (fun x hx y hy => off x (yes x hx) y (yes y hy))
  rw [perm G.rel q,q.length_eq,k,ct] at h2
  have len := p.length_eq
  have len' := q.length_eq
  simp only [List.length_append] at len len'
  exact ⟨h1,h2,by unfold Graph.size;omega,by unfold Graph.size;omega⟩

noncomputable def W (r T n d : ℕ) := spectrum (window r T) n d
theorem obstructionPair {z : ℕ × ℕ} (h : z ∈ W r T n d) :
    B r 2 ≤ z.1 ∧ z.1 + B T 2 ≤ B n 2 ∧ r≤n ∧ T≤n := by
  obtain ⟨G,rfl,⟨g,f,_⟩,rfl⟩ := member.mp h
  obtain ⟨e,s,p⟩ := f T le_rfl
  have h := obstruction p
  rw [e,s 2] at h
  exact h

def solid (m : ℕ) := tall m Graph.empty
theorem solidSize (m : ℕ) : (solid m).size = m := by
  rw [solid,tallSize,show Graph.empty.size=0 from rfl,zero_add]
theorem solidEdges (m : ℕ) : c (solid m).rel (solid m).w 2 = B m 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change c (cone (solid m)).rel (cone (solid m)).w (1+1) = _
    rw [coneC,ih,c1,pas2]
    exact congrArg _ (solidSize m)

theorem force (hd : 1≤d) (hm : m≤n)
    (many : M n d < (W r T n d).card + M m d)
    (Q : Graph) (sz : Q.size = n-m) :
    ∃ z ∈ W r T n d, ∃ A : Graph, A.size=m ∧ z = profile d (Q.join A) := by
  have hn : Q.size ≤ n := by omega
  by_cases h : Disjoint (W r T n d) (spectrum (fixedBlock Q) n d)
  · have e : W r T n d ∪ spectrum (fixedBlock Q) n d ⊆ spectrum free n d :=
      Finset.union_subset (Marked.sub (fun _ _ => trivial)) (Marked.sub (fun _ _ => trivial))
    have s := Finset.card_le_card e
    rw [Finset.card_union_of_disjoint h,countBlock Q hn hd,sz,Nat.sub_sub_self hm,countFree] at s
    omega
  obtain ⟨z,a,b⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨_,l,⟨A,rfl⟩,rfl⟩ := member.mp b
  rw [unionSize] at l
  exact ⟨_,a,A,by omega,rfl⟩

theorem pressure (hd : 1≤d) (hm : m≤n)
    (many : M n d < (W r T n d).card + M m d) :
    (r+T)*(r+T) ≤ 6*m*n + 4*n := by
  obtain ⟨_,a,A,ha,rfl⟩ := force hd hm many (blank (n-m)) (blankSize _)
  obtain ⟨_,b,D,_,rfl⟩ := force hd hm many (solid (n-m)) (solidSize _)
  obtain ⟨lo,_,l,_⟩ := obstructionPair a
  obtain ⟨_,hi,_,k⟩ := obstructionPair b
  simp only [Marked.profile,GP.Rows.union,blankZero,zero_add,solidEdges] at lo hi
  have e : B r 2 ≤ B m 2 := lo.trans (by rw [←ha]; exact cap _ _ _)
  rw [show c (solid (n-m)).rel (solid (n-m)).w (1+1) = B (n-m) 2 from solidEdges _] at hi
  have f : B (n-m) 2 + B T 2 ≤ B n 2 := by omega
  have g : r*r ≤ m*m + n := by have := tri r; have := tri m; omega
  have v : T*T ≤ 2*m*n + n := by
    have h : (n-m)*(n-m) + 2*m*n = n*n + m*m := by
      have := Nat.sub_add_cancel hm
      nlinarith only [this,congrArg (fun x : ℕ => x*x) this,congrArg (fun x : ℕ => 2*m*x) this]
    have := tri (n-m)
    have := tri T
    have := tri n
    omega
  have cross : 2*r*T ≤ r*r + T*T := by
    zify
    nlinarith only [sq_nonneg ((r:ℤ)-T)]
  linarith only [g,v,cross,Nat.mul_le_mul_left m hm]
end GP.Window
