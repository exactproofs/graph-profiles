import FiniteTargets
import SharpWindow
namespace Article
open GP GP.PaperTargets

theorem sharp : Reading.sharp := by
  intro d r T n hd hr hT
  constructor
  · intro hn
    rw [window_eq hd,M,Joint.count_eq]
    exact Window.sharpLower hr hT (by omega) hn
  · intro lt
    ext z
    constructor
    swap
    · exact fun hz => False.elim hz
    rintro ⟨_,_,g,q,_⟩
    obtain ⟨sz,_,bk⟩ := q T le_rfl
    exact ((Nat.not_le_of_lt lt) ((Window.enoughSpace bk).trans_eq sz)).elim
end Article
