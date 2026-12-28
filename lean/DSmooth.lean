import WeightedCliques

noncomputable section
namespace GP.All
open GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


theorem averageMax {A : ℝ} (v : List ℝ) (r : ℕ)
    (nn : ∀ x∈v, 0≤x) (sum : es v 1=v.length*A) :
    es v r≤block v.length A r := by
  let m := v.length
  let n := es v 1
  let valid := fun w : List ℝ => (∀ x∈w, 0≤x) ∧ es w 1=n ∧ es v r≤es w r
  let S := (Set.Icc (0:Fin m → ℝ) (fun _ => n) ∩ {g | es (List.ofFn g) 1=n}) ∩
        {g | es v r ≤ es (List.ofFn g) r}
  have box (f : Fin m → ℝ) : f∈S ↔ valid (List.ofFn f) := by
    constructor
    · rintro ⟨⟨⟨lo,_⟩,h⟩,q⟩
      refine ⟨?_,h,q⟩
      intro x hx
      obtain ⟨i,rfl⟩ := (List.mem_ofFn _ _).mp hx
      exact lo i
    rintro ⟨p,h,q⟩
    have mem (i : Fin m) : f i ∈ List.ofFn f := (List.mem_ofFn _ _).mpr ⟨i,rfl⟩
    exact ⟨⟨⟨fun i => p _ (mem i),fun i => (esBound p (mem i)).trans h.le⟩,h⟩,q⟩
  have compact : IsCompact S :=
    (isCompact_Icc.inter_right (isClosed_eq (coordinates m 1) continuous_const)).inter_right
      (isClosed_le continuous_const (coordinates m r))
  have yes : v.get∈S := (box v.get).mpr (by rw [List.ofFn_get];exact ⟨nn,rfl,le_rfl⟩)
  obtain ⟨g,hg,h⟩ := compact.exists_isMaxOn ⟨_,yes⟩ (coordinates m 2).continuousOn
  let w := List.ofFn g
  have wl : w.length=v.length := List.length_ofFn _
  obtain ⟨ok,eq,le⟩ := (box _).mp hg
  change es v r≤es w r at le
  have best (t : List ℝ) (l : t.length=m) (vt : valid t) : es t 2≤es w 2 := by
    obtain ⟨f,hf⟩ : ∃ f : Fin m → ℝ, List.ofFn f=t := by rw [←l];exact ⟨t.get,List.ofFn_get _⟩
    rw [←hf];exact h ((box f).mpr (by rwa [hf]))
  have all (x : ℝ) (u : List ℝ) (perm : w.Perm (x::u)) (y : ℝ) (hy : y∈u) : y=x := by
    by_contra ne
    obtain ⟨t,pt⟩ : ∃ t, w.Perm (x::y::t) :=
      ⟨_,perm.trans (List.Perm.cons _ (List.perm_cons_erase hy))⟩
    have nt : ∀ z ∈ x::y::t, 0≤z := fun z hz => ok z (pt.mem_iff.mpr hz)
    have nt' : ∀ z ∈ t, 0≤z := fun z hz => nt z (by simp [hz])
    let a := (x+y)/2
    have pa : 0≤a := by unfold a;linarith [nt x (by simp),nt y (by simp)]
    have inc : x*y<a*a := by unfold a;linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    have e : 2*a=x+y := by unfold a;ring
    have diff (k : ℕ) : es (a::a::t) (k+2)=es (x::y::t) (k+2)+(a*a-x*y)*es t k := by
      simp only [esC]
      linear_combination es t (k+1) * e
    have m1 : es (x::y::t) 1=n := (esPerm pt 1).symm.trans eq
    have m2 : es (a::a::t) 1=n := by simp only [esC,es0] at m1 ⊢;linarith
    have b : es (x::y::t) r ≤ es (a::a::t) r := by
      match r with
      | 0 => exact le_rfl
      | 1 => exact le_of_eq (m1.trans m2.symm)
      | k+2 => rw [diff];exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr inc.le) (esNN nt' _))
    have z := best (a::a::t) (by simp [m,←wl,pt.length_eq]) ⟨by
      intro z hz; simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|l
      · exact pa
      · exact pa
      exact nt' _ l,m2,le.trans ((esPerm pt _).le.trans b)⟩
    rw [diff 0,es0,esPerm pt] at z
    linarith
  apply le.trans
  rw [←wl]
  cases hx : w with
  | nil => simpa [block] using (esEq A 0 r).le
  | cons x u =>
    have p : w.Perm (x::u) := by rw [hx]
    have f : w=List.replicate w.length x := same x w (by
      intro y hy
      rcases List.mem_cons.mp (p.mem_iff.mp hy) with t|t
      · exact t
      exact all x u p y t)
    have sn : es w 1=w.length*A := eq.trans (by rw [wl];exact sum)
    have z := esEq x w.length 1
    rw [← f,sn] at z
    simp [block] at z
    have ax := z.resolve_right (by simp [hx])
    rw [←hx]
    exact (congrArg (fun t => es t r) f).le.trans ((esEq x _ r).le.trans (by rw [ax]))
end GP.All
