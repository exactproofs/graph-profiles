import QLift

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def e2 (s a z : ℝ) := choose2 s*a^2+(s-1)*a*z+choose2 z
def e3 (s a z : ℝ) := choose3 s*a^3+choose2 (s-1)*a^2*z+(s-2)*a*choose2 z+choose3 z
def e4 (s a z : ℝ) := choose4 s*a^4+choose3 (s-1)*a^3*z+choose2 (s-2)*a^2*choose2 z+
  (s-3)*a*choose3 z+choose4 z
structure FlatCounts (w : Word) (s a z : ℝ) : Prop where
  one : (elem w 1:ℝ)=s*a+z
  two : (elem w 2:ℝ)=e2 s a z
  three : (elem w 3:ℝ)=e3 s a z
  four : (elem w 4:ℝ)=e4 s a z
theorem grow {w : Word} {s z : ℝ} {a : ℕ} (h : FlatCounts w s a z) (b : ℕ) (hb : b=a ∨ b=a+1) :
    FlatCounts (b::w) (s+1) a (z+(b:ℝ)-a) := by
  constructor <;> simp only [show elem (b::w) 1=elem w 1+b*elem w 0 from elemStep b w 0,show elem (b::w) 2=elem w 2+b*elem w 1 from elemStep b w 1,show elem (b::w) 3=elem w 3+b*elem w 2 from elemStep b w 2,show elem (b::w) 4=elem w 4+b*elem w 3 from elemStep b w 3] <;> push_cast <;>
    simp only [elemZero,h.one,h.two,h.three,h.four,Nat.cast_one] <;>
    rcases hb with rfl|rfl <;> push_cast <;> try simp only [e2,e3,e4,choose2,choose3,choose4]
  all_goals ring
theorem flatCounts (w : Word) (a : ℕ) (h : ∀ b∈w, a≤b ∧ b≤a+1) :
    ∃ z : ℝ, 0≤z ∧ z≤w.length ∧ FlatCounts w w.length a z := by
  induction w with
  | nil =>
    refine ⟨0,le_rfl,by simp,?_⟩
    constructor <;> norm_num [elem,ext,e2,e3,e4,choose2,choose3,choose4]
  | cons b w ih =>
    obtain ⟨z,l,r,t⟩ := ih (fun x hx => h _ (by simp [hx]))
    have m := h b (by simp)
    have g := grow t b (by omega)
    rw [List.length_cons];push_cast
    refine ⟨_,?_,?_,g⟩
    · linarith [show (a:ℝ)≤b by exact_mod_cast m.1]
    linarith [show (b:ℝ)≤a+1 by exact_mod_cast m.2]

end GP.Q
