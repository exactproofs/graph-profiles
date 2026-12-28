import WIso
import BLink
namespace GP.Window
open GP.Rows GP.Marked
set_option maxHeartbeats 1400000
def liftRel (R : GP.Relation) : GP.Relation where
  edge
    | 0,0 => false
    | _+1,0 | 0,_+1 => true
    | x+1,y+1 => R.edge x y
  sym := by rintro (_|a) (_|b) <;> first | rfl | exact R.sym _ _
  irr := by rintro (_|a); rfl; exact R.irr a

def cone (G : Graph) : Graph := ⟨liftRel G.rel,0 :: G.w.map Nat.succ⟩
def tall : ℕ → Graph → Graph
  | 0,G => G
  | j+1,G => cone (tall j G)

@[simp] theorem liftEq (R : GP.Relation) (i j : ℕ) :
    (liftRel R).edge i.succ j.succ = R.edge i j := rfl
@[simp] theorem lift0 (R : GP.Relation) (i : ℕ) :
    (liftRel R).edge 0 i.succ = true := rfl
@[simp] theorem lift1 (R : GP.Relation) (i : ℕ) :
    (liftRel R).edge i.succ 0 = true := rfl

theorem coneC (G : Graph) (j : ℕ) :
    c (cone G).rel (cone G).w (j+1) = c G.rel G.w (j+1) + c G.rel G.w j := by
  simp only [cone,GP.Rows.cons,List.filter_map,Function.comp_def,lift0,List.filter_true,
    relabel _ _ _ (liftEq G.rel)]

theorem coneSize (G : Graph) : (cone G).size = G.size + 1 := by simp [cone,Graph.size]
theorem tallSize (j : ℕ) (G : Graph) : (tall j G).size = G.size + j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tall,coneSize,ih,Nat.add_assoc]

def same (G H : Graph) := ∀ j, c G.rel G.w j = c H.rel H.w j
theorem tallSame {G H : Graph} (h : same G H) (j : ℕ) : same (tall j G) (tall j H) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rintro (_|k)
    · rfl
    rw [tall,tall,coneC,coneC,ih,ih]

def bump (p : ℕ × ℕ) := (p.1+1,p.2+p.1)
def undo (p : ℕ × ℕ) := (p.1-1,p.2-(p.1-1))
theorem coneHist (G : Graph) : dist (cone G) =
    (G.size,c G.rel G.w 2) :: (dist G).map bump := by
  have h (x : ℕ) : localPair (cone G).rel (cone G).w x.succ =
      bump (localPair G.rel G.w x) := by
    let H : Graph := ⟨G.rel,G.w.filter (G.rel.edge x)⟩
    have e : (cone G).w.filter ((cone G).rel.edge x.succ) = (cone H).w := by
      simp [cone,List.filter_map,Function.comp_def,H]
    unfold localPair
    rw [e]
    exact Prod.ext (coneSize H) (by
      change c (cone H).rel (cone H).w (1+1) = _
      rw [coneC,c1]; rfl)
  have z : localPair (cone G).rel (cone G).w 0 = (G.size,c G.rel G.w 2) := by
    simp [localPair,cone,Relation.irr,List.filter_map,Function.comp_def,Graph.size,
      relabel _ _ _ (liftEq G.rel)]
  rw [dist,show (cone G).w = 0 :: G.w.map Nat.succ from rfl,List.map_cons]
  exact congrArg₂ List.cons z (by
    simp only [List.map_map,Function.comp_def,dist]
    exact List.map_congr_left (fun x _ => h x))

theorem descend {G H : Graph} (s : same G H) (j : ℕ)
    (h : (dist (tall j G)).Perm (dist (tall j H))) : (dist G).Perm (dist H) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have u := tallSame s j
    have e : (tall j G).size = (tall j H).size := by simpa [Graph.size] using u 1
    rw [tall,tall,coneHist,coneHist,e,u 2] at h
    apply ih
    have left : undo ∘ bump = id := by funext p; simp [Function.comp_def,undo,bump]
    simpa only [List.map_map,left,List.map_id] using h.cons_inv.map undo

theorem cancel {G H A : Graph} (h : (G.join A).Iso (H.join A)) :
    (dist G).Perm (dist H) := by
  have p := isoDist h
  rw [distAdd,distAdd] at p
  apply List.perm_iff_count.mpr
  intro i
  have := List.perm_iff_count.mp p i
  simp only [List.count_append] at this
  omega

theorem coneBook {G : Graph} {r t : ℕ} (h : book r t G) : book (r+1) t (cone G) := by
  obtain ⟨S,sz,one,cl,ct,single,off⟩ := h
  let L := insert 0 (S.image Nat.succ)
  have eq : common (cone G) L = (common G S).image Nat.succ := by
    ext x
    cases x with
    | zero => simp [common,L,cone,Relation.irr]
    | succ x => simp [common,L,cone]
  have once (x : ℕ) : (cone G).w.count x.succ = G.w.count x := by
    simp [cone,List.count_cons,List.count_map_of_injective _ _ Nat.succ_injective]
  refine ⟨L,by simp [L,Finset.card_image_of_injective _ Nat.succ_injective,sz],?_,?_,
    by rw [eq,Finset.card_image_of_injective _ Nat.succ_injective,ct],?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · simp [cone,List.count_cons,List.count_eq_zero_of_not_mem]
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (once a).trans (one a ha)
  · intro x hx y hy ne
    rcases Finset.mem_insert.mp hx with rfl|hx
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · exact (ne rfl).elim
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      rfl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rfl
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact cl a ha b hb (fun e => ne (congrArg _ e))
  · rw [eq]
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (once a).trans (single a ha)
  rw [eq]
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact off a ha b hb

theorem joinBook {G : Graph} {r t : ℕ} (hr : 0<r) (h : book r t G) (A : Graph) :
    book r t (G.join A) := by
  obtain ⟨S,sz,one,cl,ct,single,off⟩ := h
  have inj : Function.Injective GP.left := by intro x y he; unfold GP.left at he; omega
  have eq : common (G.join A) (S.image GP.left) = (common G S).image GP.left := by
    ext x
    simp only [common,Finset.mem_filter,List.mem_toFinset,Graph.join,List.mem_append]
    constructor
    · rintro ⟨hx,e⟩
      rcases hx with hx|hx
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha,?_⟩,rfl⟩
        intro y hy
        simpa using e _ (Finset.mem_image_of_mem GP.left hy)
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (sz.symm ▸ hr : 0<S.card)
      have := e _ (Finset.mem_image_of_mem GP.left hb)
      simp at this
    intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,e⟩ := Finset.mem_filter.mp ha
    refine ⟨Or.inl (List.mem_map.mpr ⟨a,List.mem_toFinset.mp ha,rfl⟩),?_⟩
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    simpa using e b hb
  have once (x : ℕ) : (G.join A).w.count (GP.left x) = G.w.count x := by
    have hn : GP.left x ∉ A.w.map GP.right := by
      intro hx
      obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
      unfold GP.left GP.right at ha
      omega
    rw [Graph.join,List.count_append,List.count_eq_zero_of_not_mem hn,Nat.add_zero,
      List.count_map_of_injective _ _ inj]
  refine ⟨_,(Finset.card_image_of_injective _ inj).trans sz,?_,?_,
    by rw [eq,Finset.card_image_of_injective _ inj,ct],?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (once a).trans (one a ha)
  · intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (ll _ _ _ _).trans (cl a ha b hb (fun e => ne (congrArg _ e)))
  · rw [eq]
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (once a).trans (single a ha)
  rw [eq]
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact (ll _ _ _ _).trans (off a ha b hb)
end GP.Window
