import PaperTargets
import Window17

namespace GP.PaperTargets
open GP.Marked Filter
open scoped Topology
set_option maxHeartbeats 850000
theorem window_eq {d : ℕ} (hd : 3≤d) (n r T : ℕ) :
    (W d n r T).ncard = (Window.W r T n d).card := by
  suffices q : W d n r T = (Window.W r T n d : Set (ℕ × ℕ)) by
    rw [q,Set.ncard_coe_Finset]
  ext z
  change _ ↔ z ∈ spectrum (Window.window r T) n d
  rw [member]
  constructor
  · rintro ⟨v,rfl,g,s,ne⟩
    obtain ⟨n0,c0,_⟩ := s 0 (Nat.zero_le _)
    refine ⟨g 0,n0,⟨g,?_,fun i hi j hj e => Classical.byContradiction (fun bad => ne i hi j hj bad e)⟩,
      Prod.ext (c0 2 (by decide)) (c0 d (by omega))⟩
    intro i hi
    obtain ⟨ni,ci,b⟩ := s i hi
    refine ⟨ni.trans n0.symm,?_,b⟩
    rintro (_|k)
    · rfl
    exact (ci _ (by omega)).trans (c0 _ (by omega)).symm
  rintro ⟨G,sz,⟨g,s,ne⟩,rfl⟩
  refine ⟨clique G,rfl,g,?_,fun i hi j hj bad e => bad (ne i hi j hj e)⟩
  intro i hi
  obtain ⟨ni,ci,b⟩ := s i hi
  exact ⟨ni.trans sz,fun j _ => ci j,b⟩

theorem article17 : WindowTarget := by
  intro d hd
  constructor
  · intro n r T hr hn
    rw [window_eq hd,M,Joint.count_eq]
    exact Window.lower hr (by omega) hn
  intro r T hr
  simp only [window_eq hd,M,Joint.count_eq,←Nat.cast_add]
  exact (Window.theorem17 hd r T hr).2
end GP.PaperTargets

namespace Article
open GP.PaperTargets
theorem window : WindowTarget := article17
end Article
