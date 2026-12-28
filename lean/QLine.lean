import QRay
import QComplete
import QForm

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


variable (R : Relation)
def along (s a : ℝ) (w : Pop) :=
  ∀ b : ℝ, 0≤b → b≤a → mass w=s*a+b → num R w 2=ref2 s a b → ref4 s a b ≤ num R w 4

theorem pairStep {s a : ℝ} (h : 3≤s) (p : 0<a)
    {i j : Nat} {x y : ℝ} {w : Pop} (edge : R.edge i j=false)
    (ok : OK ((i,x)::(j,y)::w))
    (ih : ∀ t : Pop, t.length≤w.length+1 → OK t → along R s a t) :
    along R s a ((i,x)::(j,y)::w) := by
  let val := fun (l k : Nat) => num R (near R w (l,0)) k
  have wx := ok (i,x) (by simp)
  have wy := ok (j,y) (by simp)
  have ow := ok_tail (ok_tail ok)
  have small (X Y b : ℝ) (hx : 0≤X) (hy : 0≤Y) (lo : 0≤b) (hi : b≤a)
      (n : X+(Y+mass w)=s*a+b) (e : num R w 2+Y*val j 1+X*val i 1=ref2 s a b)
      (ex : X=0 ∨ Y=0 ∨ b=0 ∨ b=a) :
      ref4 s a b ≤ num R w 4+Y*val j 3+X*val i 3 := by
    rcases ex with z|z|z
    · subst X
      have g := ih ((j,Y)::w) (by simp) (by intro q hq;rcases List.mem_cons.mp hq with rfl|u;exact hy;exact ow q u)
      simp only [zero_mul,add_zero,zero_add] at n e ⊢
      exact g b lo hi (by rw [mass_cons];exact n) e
    · subst Y
      have g := ih ((i,X)::w) (by simp) (by intro q hq;rcases List.mem_cons.mp hq with rfl|u;exact hx;exact ow q u)
      simp only [zero_mul,add_zero,zero_add] at n e ⊢
      exact g b lo hi (by rw [mass_cons];exact n) e
    have H : OK ((i,X)::(j,Y)::w) := by
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl|rfl|u
      · exact hx
      · exact hy
      exact ow q u
    rw [show num R w 4+Y*val j 3+X*val i 3=num R ((i,X)::(j,Y)::w) 4 from
      (formula R w edge X Y 3).symm]
    exact border4 R H h p (by rw [mass_cons,mass_cons];exact n)
      (by rw [formula R w edge X Y 1];exact e) z
  intro b lo hi n e
  rw [mass_cons,mass_cons] at n
  rw [formula R w edge x y 1] at e
  rw [formula R w edge x y 3]
  change 0≤x at wx
  change 0≤y at wy
  change x+(y+mass w)=s*a+b at n
  change num R w 2+y*val j 1+x*val i 1=ref2 s a b at e
  change ref4 s a b ≤ num R w 4+y*val j 3+x*val i 3
  by_cases bd : x=0 ∨ y=0 ∨ b=0 ∨ b=a
  · exact small x y b wx wy lo hi n e bd
  let d := choose3 s*a^3
  obtain ⟨u,v,ne,ed,cost⟩ := direction (val i 1-s*a) (val j 1-s*a) (val i 3-d) (val j 3-d)
  push_neg at bd
  obtain ⟨t,ht,hx,hy,hb,ha,ex⟩ := boundaryHit (lt_of_le_of_ne wx bd.1.symm)
    (lt_of_le_of_ne wy bd.2.1.symm) (lt_of_le_of_ne lo bd.2.2.1.symm)
    (lt_of_le_of_ne hi bd.2.2.2) ne
  have g := small _ _ _ hx hy hb ha (by linarith only [n])
    (by unfold ref2 at e ⊢;linarith only [e,congrArg (fun z => t*z) ed]) ex
  have cut := mul_nonpos_of_nonneg_of_nonpos ht.le cost
  unfold d at cut
  unfold ref4 at g ⊢
  linarith only [g,cut]

theorem line4 {w : Pop} {s : ℕ} {a : ℝ} (h : 3≤s) (p : 0<a) (ok : OK w) :
    along R s a w := by
  suffices all : ∀ n : Nat, ∀ t : Pop, t.length≤n → OK t → along R s a t from
    all _ w (le_refl _) ok
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t len valid
    rcases separate R t with c|⟨⟨i,x⟩,⟨j,y⟩,v,g,edge⟩
    · exact fun _ l r N E => completeBound R c valid h p l r N E
    have z := g.length_eq
    simp only [List.length_cons] at z
    have m : mass t=mass ((i,x)::(j,y)::v) := by rw [←num_one R,←num_one R,shuffle R g]
    have vOk : OK ((i,x)::(j,y)::v) := fun q hq => valid q (g.mem_iff.mpr hq)
    unfold along
    rw [m,shuffle R g,shuffle R g]
    exact pairStep R (by exact_mod_cast h) p edge vOk (ih (v.length+1) (by omega))

end GP.Q
