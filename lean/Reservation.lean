import SeedCases
namespace Article
open GP GP.Minimum GP.PaperTargets Reading
set_option maxHeartbeats 1700000
theorem reservation : Reading.reservation := by
  intro d r T n hd hr hn
  have lift {q k : ℕ} (a : q ≤ r) (s : Seed q T k) (e : r+T+slack r T = k+(r-q)) :
      PaperTargets.M d (n-(r+T+slack r T)) ≤ (PaperTargets.W d n r T).ncard := by
    rw [e,window_eq hd,PaperTargets.M,Joint.count_eq]
    exact liftSeed hr a (by omega) s (e ▸ hn)
  rcases T with _|⟨_|⟨_|⟨_|⟨_|T⟩⟩⟩⟩
  · exact lift hr kit10 (by rw [slack] <;> omega)
  · exact lift hr kit11 (by rw [slack]; omega)
  · by_cases eq : r = 1
    · exact lift hr kit12 (by simp [slack,eq])
    exact lift (by omega : 2 ≤ r) kit22 (by simp [slack,eq];omega)
  · exact lift hr kit13 (by rw [slack]; omega)
  · by_cases eq : r = 1
    · exact lift hr kit14 (by simp [slack,eq])
    exact lift (by omega : 2 ≤ r) kit24 (by simp [slack,eq];omega)
  exact (Article.sharp d r (T+5) n hd hr (by omega)).1 hn

theorem attainedOrder {d r T n : ℕ} (hd : 3≤d) (hr : 1≤r) (hn : r+T+slack r T ≤ n) :
    (PaperTargets.W d n r T).Nonempty := by
  have h := Article.reservation d r T n hd hr hn
  let m := n - (r + T + slack r T)
  have f : (Joint.attained m d).Finite := by
    rw [Joint.attained_eq]
    exact Finset.finite_toSet _
  have pos : 0 < (Joint.attained m d).ncard :=
    (Set.ncard_pos f).mpr ⟨_, (⊥ : SimpleGraph (Fin m)), rfl⟩
  have hw := pos.trans_le h
  exact (Set.ncard_pos (Set.finite_of_ncard_pos hw)).mp hw
end Article
