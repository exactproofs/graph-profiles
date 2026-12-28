import QBase

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def tot (w : Pop) (f : ℝ → ℝ) : ℝ := (w.map (fun p => f p.2)).sum
def power (w : Pop) (k : ℕ) := tot w (·^k)
def energy4 (n e q a : ℝ) :=
  (n^4-6*n^2*(n^2-2*e)+3*(n^2-2*e)^2-24*q)/2+
    (12*a*n-18*a^2)*(n^2-2*e)-(12*a^2*n-24*a^3)*n

def full (R : Relation) : Pop → Prop
 | [] => True
 | p::w => near R w p=w ∧ full R w

theorem moments (R : Relation) {w : Pop} (c : full R w) :
    (mass w)^2-2*num R w 2=power w 2 ∧
    6*num R w 3 = mass w^3-3*mass w*power w 2+2*power w 3 ∧
    24*num R w 4 = mass w^4-6*mass w^2*power w 2+3*(power w 2)^2+
      8*mass w*power w 3-6*power w 4 := by
  induction w with
  | nil => simp [power,tot]
  | cons p w ih =>
    rw [full] at c
    obtain ⟨h,g,j⟩ := ih c.2
    have pe (k : ℕ) : power (p::w) k=p.2^k+power w k := by simp [power,tot]
    rw [mass_cons,num_step R _ _ 1,num_step R _ _ 2,num_step R _ _ 3,c.1,num_one,pe,pe,pe]
    norm_num only [show 1+1=2 by rfl,show 2+1=3 by rfl,show 3+1=4 by rfl]
    refine ⟨by linarith only [h],?_,?_⟩
    · linarith only [g,congrArg (fun z => p.2*z) h]
    · linarith only [j,congrArg (fun z => p.2*z) g]

theorem power_le {w : Pop} {p : Cell} (hp : p∈w) : p.2^2 ≤ power w 2 := by
  suffices both : 0≤power w 2 ∧ ∀ x∈w, x.2^2≤power w 2 from both.2 p hp
  clear hp
  induction w with
  | nil => simp [power,tot]
  | cons x w h =>
    rw [show power (x::w) 2=x.2^2+power w 2 by simp [power,tot]]
    refine ⟨add_nonneg (sq_nonneg _) h.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · exact le_add_of_nonneg_right h.1
    exact (h.2 y e).trans (le_add_of_nonneg_left (sq_nonneg _))

end GP.Q
