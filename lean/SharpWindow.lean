import SharpFamily
import PaperBridge
namespace GP.Window
open GP.Rows GP.Marked
set_option maxHeartbeats 1500000
theorem noHigh {G : Graph} (h : sparse G) (l : Word) (sub : ∀ i ∈ l, i ∈ G.w)
    (j : ℕ) : c G.rel l (j+3) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ind : Independent G.rel (l.filter (G.rel.edge a)) := by
      intro x hx y hy
      obtain ⟨px,ex⟩ := List.mem_filter.mp hx
      obtain ⟨py,ey⟩ := List.mem_filter.mp hy
      exact h a (sub _ (by simp)) x (sub _ (by simp [px])) y (sub _ (by simp [py])) ex ey
    rw [GP.Rows.cons,ih (fun _ hx => sub _ (by simp [hx])),independentZero ind (by omega)]

theorem oneBook {G : Graph} (nd : G.w.Nodup) (s : sparse G)
    {t : ℕ} (a : t ∈ degrees G) : book 1 t G := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
  have eq : common G {x} = (G.w.filter (G.rel.edge x)).toFinset := by
    ext z; simp [common,G.rel.sym z x]
  refine ⟨{x},rfl,?_,?_,by rw [eq,List.toFinset_card_of_nodup (nd.filter _)];rfl,?_,?_⟩
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact List.count_eq_one_of_mem nd hx
  · simp
  · intro y hy
    exact List.count_eq_one_of_mem nd (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
  rw [eq]
  intro y hy z hz
  obtain ⟨my,ey⟩ := List.mem_filter.mp (List.mem_toFinset.mp hy)
  obtain ⟨mz,ez⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
  exact s x hx y my z mz ey ez

theorem sharpLower {r T n d : ℕ} (hr : 0<r) (hT : 5 ≤ T) (hd : 1≤d) (hn : r+T≤n) :
    M (n-(r+T)) d ≤ (spectrum (window r T) n d).card := by
  have ex (t : ℕ) : feasible T (signature T (min t T)) := buildSig hT (min_le_right ..)
  unfold feasible at ex
  choose g prop using ex
  have fact {t} (ht : t ≤ T) :
      (g t).w.Nodup ∧ sparse (g t) ∧ c (g t).rel (g t).w 2 = T ∧
      (degrees (g t)).Perm (signature T t) := by
    simpa only [min_eq_left ht] using prop t
  have sz {t} (ht : t ≤ T) : (g t).size = T+1 := by
    have e := (fact ht).2.2.2.length_eq.trans (sigFacts hT ht).1
    simpa only [degrees,List.length_map,Graph.size] using e
  have sm {t u} (ht : t ≤ T) (hu : u ≤ T) : same (g t) (g u) := by
    rintro (_|_|_|j)
    · rfl
    · rw [c1,c1]; exact (sz ht).trans (sz hu).symm
    · exact (fact ht).2.2.1.trans (fact hu).2.2.1.symm
    rw [noHigh (fact ht).2.1 _ (fun _ h => h),noHigh (fact hu).2.1 _ (fun _ h => h)]
  let b := fun t => tall (r-1) (g t)
  have size {t} (ht : t ≤ T) : (b t).size = r+T := by
    unfold b; rw [tallSize,sz ht]; omega
  have hz := Nat.zero_le T
  have base := size hz
  rw [←base] at hn ⊢
  apply (bounds _ hn hd ?_).1
  intro A
  refine ⟨fun t => (b t).join A,?_,?_⟩
  · intro t ht
    refine ⟨by rw [unionSize,unionSize,size ht,base],?_,joinBook hr ?_ A⟩
    · rintro (_|k)
      · rfl
      rw [GP.Rows.union,GP.Rows.union,tallSame (sm ht hz) (r-1) (k+1)]
    have q (j : ℕ) : book (j+1) t (tall j (g t)) := by
      induction j with
      | zero => exact oneBook (fact ht).1 (fact ht).2.1 ((fact ht).2.2.2.mem_iff.mpr (sigFacts hT ht).2.1)
      | succ _ ih => exact coneBook ih
    simpa only [Nat.sub_add_cancel hr] using q (r-1)
  intro t ht u hu e
  have p := descend (sm ht hu) (r-1) (cancel e)
  have q : (degrees (g t)).Perm (degrees (g u)) := by
    simpa only [degrees,dist,List.map_map,Function.comp_def,localPair,degree] using p.map Prod.fst
  exact sigCancel hT ht hu ((fact ht).2.2.2.symm.trans (q.trans (fact hu).2.2.2))

theorem enoughSpace {r t : ℕ} {G : Graph} (h : book r t G) : r+t ≤ G.size := by
  obtain ⟨S,sz,one,_,ct,_,_⟩ := h
  have ds : Disjoint S (common G S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have e := (Finset.mem_filter.mp hy).2 x hx
    rw [Relation.irr] at e; contradiction
  have sub : S ∪ common G S ⊆ G.w.toFinset := by
    intro a ha
    rcases Finset.mem_union.mp ha with m|m
    · exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by rw [one a m]; decide))
    · exact (Finset.mem_filter.mp m).1
  rw [←sz,←ct,←Finset.card_union_of_disjoint ds]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)
end GP.Window
