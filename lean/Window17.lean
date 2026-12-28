import WLimit
import BResult

namespace GP.Window
open GP.Rows GP.Marked Filter
open scoped Topology

/-- Theorem 17. Distinct attainable pairs are counted once. -/
theorem theorem17 {d : ℕ} (hd : 3≤d) (r T : ℕ → ℕ) (hr : ∀ n, 1 ≤ r n) :
    (∀ n, r n + T n + 3 ≤ n →
      M (n-(r n+T n+3)) d ≤ (W (r n) (T n) n d).card) ∧
    (Tendsto (shareW d r T) atTop (𝓝 1) ↔
      Tendsto (fun n => ((r n+T n:ℕ):ℝ)/n) atTop (𝓝 0)) := by
  refine ⟨fun n hn => lower (hr n) (by omega) hn, necessary hd (GP.Marked.leading hd), ?_⟩
  intro smallRT
  have sm := reserveSmall (r:=r) (T:=T) smallRT
  apply squeezeCount hd sm
  · filter_upwards [sizeRoom sm] with n hn
    exact lower (hr n) (by omega) (by omega)
  exact Eventually.of_forall (fun n => by
    rw [←countFree]
    exact Finset.card_le_card (Marked.sub (fun _ _ => trivial)))

end GP.Window
