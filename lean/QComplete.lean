import QPack

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


theorem enough {s : ℕ} {a b z n : ℝ} (h : 3≤s) (p : 0<a) (lo : 0≤b) (hi : b≤a)
    (len : n=s*a+b) (bd : z^2≤s*a^2+b^2) :
    -a≤a-z ∨ -(4*n-12*a)≤3*(a-z) := by
  by_cases small : s=3
  · subst s; norm_num at bd
    left; nlinarith [sq_nonneg (z-2*a)]
  have g : (4:ℝ)≤s := by exact_mod_cast (show 4≤s by omega)
  have f : 4*a≤n := by nlinarith
  have cap : z^2≤a*n := by rw [len];nlinarith
  have wide : 9*(a*n)≤(4*n-9*a)^2 := by
    linarith only [sq_nonneg (n-4*a),mul_nonneg p.le (sub_nonneg.mpr f),sq_nonneg a]
  right
  nlinarith [sq_nonneg (3*z-(4*n-9*a))]

theorem completeBound (R : Relation) {w : Pop} {s : ℕ} {a b : ℝ}
    (c : full R w) (ok : OK w) (h : 3≤s) (p : 0<a) (lo : 0≤b) (hi : b≤a)
    (len : mass w=s*a+b) (size : num R w 2=ref2 s a b) :
    ref4 s a b ≤ num R w 4 := by
  have hs : (3:ℝ)≤s := by exact_mod_cast h
  have z : power w 2=s*a^2+b^2 := by
    rw [←(moments R c).1,size,len]
    unfold ref2 choose2;ring
  have l : 0≤4*mass w-12*a := by nlinarith
  obtain ⟨i,r,t⟩ := collect l p (show 0≤a-b by linarith) w ok (fun q hq =>
    enough h p lo hi len (by rw [←z];exact power_le hq))
  obtain ⟨e,g⟩ := expanded R c a
  have y : Y w a=(a-b)^2+((w.length:ℝ)-s-1)*a^2 := by rw [e,len,z];ring
  have u := packed p (show 0≤a-b by linarith) (show a-b≤a by linarith) l y r t
  rw [g,size,len] at u
  unfold poly energy4 ref2 choose2 at u
  unfold ref4 choose3 choose4
  linarith only [u]

end GP.Q
