import FiniteBridge
namespace GP.Minimum
open GP.Rows GP.Marked GP.Window
set_option maxHeartbeats 1800000
abbrev Matrix := List (List Bool)
def Model (G : Graph) (m : Matrix) := ∃ w : Word, w.Perm G.w ∧ table G.rel w = m
theorem liftPerm {α β : Type} (f : α → β) {v w : List β} (p : v.Perm w)
    (l : List α) (e : l.map f = v) : ∃ t : List α, t.Perm l ∧ t.map f = w := by
  induction p generalizing l with
  | nil => exact ⟨l,List.Perm.refl _,e⟩
  | cons x _ ih =>
    cases l with
    | nil => cases e
    | cons a l =>
      obtain ⟨r,q,h⟩ := ih l (List.cons.inj e).2
      exact ⟨a::r,q.cons _,congrArg₂ List.cons (List.cons.inj e).1 h⟩
  | swap x y v =>
    rcases l with _|⟨a,_|⟨b,l⟩⟩ <;> simp only [List.map_nil,List.map_cons,List.cons.injEq] at e
    · contradiction
    · exact absurd e.2 (by simp)
    exact ⟨b::a::l,List.Perm.swap _ _ _,by simp only [List.map_cons,e.1,e.2.1,e.2.2]⟩
  | trans _ _ h k =>
    obtain ⟨t,a,b⟩ := h l e
    obtain ⟨s,c,d⟩ := k t b
    exact ⟨s,c.trans a,d⟩

abbrev Pairs := List (ℕ × ℕ)
variable {R S : GP.Relation} {u v : Word}
def aligns (R S : GP.Relation) (l : Pairs) :=
  ∀ a ∈ l, ∀ b ∈ l, R.edge a.1 b.1 = S.edge a.2 b.2
theorem aligned (l : Pairs) :
    table R (l.map Prod.fst) = table S (l.map Prod.snd) ↔ aligns R S l := by
  simp only [table,List.map_map,Function.comp_def,List.map_inj_left,aligns]
theorem zipEq (h : table R u = table S v) :
    (u.zip v).map Prod.fst = u ∧ (u.zip v).map Prod.snd = v ∧ aligns R S (u.zip v) := by
  have e := congrArg List.length h
  simp only [table,List.length_map] at e
  have a := List.map_fst_zip u v e.le
  have b := List.map_snd_zip u v e.ge
  exact ⟨a,b,(aligned _).mp (by rwa [a,b])⟩
theorem reshuffle (h : table R u = table S v) {w : Word} (p : v.Perm w) :
    ∃ t, t.Perm u ∧ table R t = table S w := by
  obtain ⟨a,b,c⟩ := zipEq h
  obtain ⟨t,pt,eq⟩ := liftPerm Prod.snd p _ b
  refine ⟨_,(pt.map Prod.fst).trans (List.Perm.of_eq a),?_⟩
  rw [←eq,aligned]
  exact fun x hx y hy => c _ (pt.mem_iff.mp hx) _ (pt.mem_iff.mp hy)
theorem iso {G H : Graph} {m : Matrix} (a : Model G m) (b : Model H m) : G.Iso H := by
  obtain ⟨_,p,e⟩ := a
  obtain ⟨_,q,f⟩ := b
  obtain ⟨_,g,h⟩ := reshuffle (e.trans f.symm) q
  exact ⟨_,g.trans p,h⟩

theorem alignedC (k : ℕ) (l : Pairs) (h : aligns R S l) :
    c R (l.map Prod.fst) k = c S (l.map Prod.snd) k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    induction l with
    | nil => rfl
    | cons x l il =>
      have t : aligns R S l := fun a ha b hb => h a (by simp [ha]) b (by simp [hb])
      rw [List.map_cons,List.map_cons,GP.Rows.cons,GP.Rows.cons,il t,List.filter_map,List.filter_map]
      have e : l.filter (R.edge x.1 ∘ Prod.fst) = l.filter (S.edge x.2 ∘ Prod.snd) := by
        apply List.filter_congr
        intro a ha
        exact h x (by simp) a (by simp [ha])
      rw [e]
      exact congrArg (_ + ·) (ih _ (fun a ha b hb =>
        t _ (List.mem_filter.mp ha).1 _ (List.mem_filter.mp hb).1))
theorem countTable (h : table R u = table S v) (k : ℕ) : c R u k = c S v k := by
  obtain ⟨a,b,e⟩ := zipEq h
  simpa only [a,b] using alignedC k _ e

theorem limited {n T : ℕ} (g : ℕ → Graph)
    (different : ∀ i ≤ T, ∀ j ≤ T, i ≠ j → ¬(g i).Iso (g j))
    (p : Fin n → Matrix) (cover : ∀ i ≤ T, ∃ k, Model (g i) (p k)) : T+1 ≤ n := by
  have ex (i : Fin (T+1)) := cover i (Nat.le_of_lt_succ i.isLt)
  choose f H using ex
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact different _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt)
      (fun a => ne (Fin.ext a)) (iso (H i) (by rw [e]; exact H j))
  simpa using Fintype.card_le_of_injective _ inj
end GP.Minimum
