import BProfiles

/- An unmarked invariant. For a vertex record its degree and the number
of edges in its open neighbourhood. The whole histogram is additive. -/
namespace GP.Window
open GP.Rows
set_option maxHeartbeats 1600000
variable {R S : GP.Relation} {u v : Word}

theorem maskRows {α : Type} {a b : Word} {f g : ℕ → Bool} {F G : ℕ → α}
    (m : a.map f = b.map g) (e : a.map F = b.map G) :
    (a.filter f).map F = (b.filter g).map G := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at m
    | cons y b =>
      simp only [List.map_cons,List.cons.injEq] at e m
      simp only [List.filter_cons,m.1]
      split <;> simp only [List.map_cons,e.1,ih m.2 e.2]

theorem maskCols {a b : Word} {f g : ℕ → Bool}
    (m : u.map f = v.map g)
    (e : a.map (fun x => u.map (R.edge x)) = b.map (fun x => v.map (S.edge x))) :
    a.map (fun x => (u.filter f).map (R.edge x)) =
    b.map (fun x => (v.filter g).map (S.edge x)) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at e
    | cons y b =>
      simp only [List.map_cons,List.cons.injEq] at e ⊢
      refine ⟨?_,ih e.2⟩
      exact maskRows m e.1

theorem mask {f g : ℕ → Bool} (m : u.map f = v.map g)
    (e : table R u = table S v) : table R (u.filter f) = table S (v.filter g) :=
  maskRows m (maskCols (R:=R) (S:=S) m (a:=u) (b:=v) e)

theorem tailEq {x y : ℕ} (e : table R (x::u) = table S (y::v)) :
    u.map (R.edge x) = v.map (S.edge y) ∧ table R u = table S v := by
  simp only [table,List.map_cons,List.cons.injEq] at e
  refine ⟨e.1.2,?_⟩
  simpa [table,List.map_map,Function.comp_def] using congrArg (List.map List.tail) e.2

theorem edgesEq (e : table R u = table S v) : c R u 2 = c S v 2 := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [table]
  | cons x u ih =>
    cases v with
    | nil => simp [table] at e
    | cons y v =>
      obtain ⟨m,h⟩ := tailEq e
      rw [edgeCons,edgeCons,ih h]
      have l := congrArg List.length (mask m h)
      simpa [table] using l

def localPair (R : GP.Relation) (u : Word) (x : ℕ) :=
  let w := u.filter (R.edge x)
  (w.length, c R w 2)

def dist (G : Graph) := G.w.map (localPair G.rel G.w)

theorem isoDist {G H : Graph} (h : G.Iso H) : (dist G).Perm (dist H) := by
  obtain ⟨a,p,e⟩ := h
  have hp : (dist G).Perm (a.map (localPair G.rel a)) := by
    have q : localPair G.rel G.w = localPair G.rel a := by
      funext x
      exact Prod.ext (p.symm.filter _).length_eq (perm _ (p.symm.filter _) _)
    rw [dist,q]
    exact p.symm.map _
  apply hp.trans
  suffices hh : ∀ b l : Word, b.map (fun x => a.map (G.rel.edge x)) =
      l.map (fun x => H.w.map (H.rel.edge x)) →
      b.map (localPair G.rel a) = l.map (localPair H.rel H.w) by
    rw [dist,hh _ _ e]
  intro b
  induction b with
  | nil => intro l he; cases l <;> simp_all
  | cons x b ih =>
    intro l he
    cases l with
    | nil => simp at he
    | cons y l =>
      simp only [List.map_cons,List.cons.injEq] at he ⊢
      have em := mask he.1 e
      exact ⟨Prod.ext (by simpa [table] using congrArg List.length em) (edgesEq em),ih l he.2⟩

@[simp] theorem ll (R S : GP.Relation) (i j : ℕ) :
    (sep R S).edge (GP.left i) (GP.left j) = R.edge i j := by
  simp [sep,GP.left,show 2*i%2=0 by omega,show 2*j%2=0 by omega]
@[simp] theorem rr (R S : GP.Relation) (i j : ℕ) :
    (sep R S).edge (GP.right i) (GP.right j) = S.edge i j := by
  simp [sep,GP.right,show (2*i+1)%2=1 by omega,show (2*j+1)%2=1 by omega,
    show (2*i+1)/2=i by omega,show (2*j+1)/2=j by omega]
@[simp] theorem lr (R S : GP.Relation) (i j : ℕ) :
    (sep R S).edge (GP.left i) (GP.right j) = false := by
  simp [sep,GP.left,GP.right,show 2*i%2=0 by omega,show (2*j+1)%2=1 by omega]
@[simp] theorem rl (R S : GP.Relation) (i j : ℕ) :
    (sep R S).edge (GP.right i) (GP.left j) = false := by rw [Relation.sym,lr]

theorem distAdd (G H : Graph) : dist (G.join H) = dist G ++ dist H := by
  simp only [dist,Graph.join,List.map_append,List.map_map,Function.comp_def,localPair,
    List.filter_append,List.filter_map,ll,lr,rl,rr,List.filter_false,List.map_nil,
    List.nil_append,List.append_nil,List.length_map,
    relabel _ _ _ (ll G.rel H.rel),relabel _ _ _ (rr G.rel H.rel)]
  rfl

end GP.Window
