import Reservation
import AlmostFull
import ThreeOutside
import Tiny5
namespace Article
open GP GP.Marked GP.Minimum GP.PaperTargets GP.Window GP.Rows Reading
set_option maxHeartbeats 3200000
theorem minimumOrder : Reading.minimumOrder := by
  intro d r T n hd hr
  refine ⟨?_,attainedOrder hd hr⟩
  rintro ⟨_,v,_,g,h,ne⟩
  obtain ⟨sn,eq,b⟩ := h T le_rfl
  obtain ⟨s0,q0,b0⟩ := h 0 (Nat.zero_le T)
  have low := (enoughSpace b).trans_eq sn
  have E (i j : ℕ) (hi : i ≤ T) (hj : 0 < j) : clique (g i) j = clique (g T) j :=
    ((h i hi).2.1 j hj).trans (eq j hj).symm
  have full (sz : n = r+T) (i j : ℕ) (hi : i ≤ T) :
      clique (g i) (j+1) = B r (j+1) + T * B r j :=
    (E i _ hi (by omega)).trans (atCapacity b (sn.trans sz) j)
  rcases T with _|⟨_|⟨_|⟨_|⟨_|T⟩⟩⟩⟩
  · exact low
  · change r+1+2 ≤ n
    by_contra! lt
    by_cases sz : n=r+1
    · exact obstruction12 b0 1 (Or.inl rfl) (s0.trans sz) (full sz 0 1 (by decide))
    have p := bookPositive b
    exact ne 0 (by decide) 1 le_rfl (by decide) (sameAlmost
      (k:=r+1) (s0.trans (by omega)) (sn.trans (by omega))
      (by rw [E 0 _ (by decide) (by omega)];exact p) p (E 0 2 (by decide) (by decide)))
  · have step : r+2 < n := by
      by_contra! le
      exact obstruction12 b0 2 (Or.inr rfl) (s0.trans (by omega)) (full (by omega) 0 1 (by decide))
    rw [slack]
    split
    · by_contra! lt
      have z := limited g ne (fun i : Fin 2 => forms4 (v 2) (v 3) i) (by
        intro j hj
        obtain ⟨sj,cj,_⟩ := h j hj
        obtain ⟨i,p⟩ := tiny4 (g j) (sj.trans (by omega))
        rw [cj 2 (by decide),cj 3 (by decide)] at p
        exact ⟨i,p⟩)
      omega
    omega
  · change r+3+1 ≤ n
    by_contra! lt
    exact obstruction3 b0 (s0.trans (by omega)) (full (by omega) 0 1 (by decide))
      (full (by omega) 0 2 (by decide))
  · rw [slack]
    split
    · by_contra! lt
      subst r
      have z := limited g ne (fun i : Fin 4 => forms5 4 0 i) (by
        intro j hj
        have a : clique (g j) 2 = 4 := full (by omega) j 1 hj
        have b : clique (g j) 3 = 0 := full (by omega) j 2 hj
        obtain ⟨i,p⟩ := tiny5 (g j) ((h j hj).1.trans (by omega)) a b
        rw [a,b] at p
        exact ⟨i,p⟩)
      omega
    exact low
  exact low

theorem single {d r T : ℕ} (hd : 3≤d) (hr : 1≤r) (z : slack r T = 0) :
    (PaperTargets.W d (r+T) r T).ncard = 1 := by
  obtain ⟨x,hx⟩ := (Article.minimumOrder d r T (r+T) hd hr).mpr (by omega)
  have only (y) (hy : y ∈ PaperTargets.W d (r+T) r T) :
      y = (B r 2 + T*B r 1,B r d + T*B r (d-1)) := by
    obtain ⟨v,rfl,g,h,_⟩ := hy
    obtain ⟨s,e,b⟩ := h T le_rfl
    have q := atCapacity b s (d-1)
    rw [Nat.sub_add_cancel (by omega)] at q
    exact Prod.ext ((e 2 (by decide)).symm.trans (atCapacity b s 1)) ((e d (by omega)).symm.trans q)
  have eq : PaperTargets.W d (r+T) r T = {x} := by
    ext y
    rw [Set.mem_singleton_iff]
    exact ⟨fun h => (only y h).trans (only x hx).symm,fun e => e.symm ▸ hx⟩
  rw [eq,Set.ncard_singleton]
end Article
