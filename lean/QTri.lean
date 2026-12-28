import QCoeff

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


theorem rowSum3 {n : ℕ} (hn : 2≤n) :
    (GP.Tri.area n:ℝ)+rows false n (B n 2)=(B n 2:ℝ)*(n:ℝ)^3 := by
  have aux (t : ℕ) (ht : t≤B n 2) :
      sum (GP.Tri.slack n) t+6*sum (GP.Tri.bottom n) t=t*n^3 := by
    induction t with
    | zero => simp [sum]
    | succ t ih =>
      have g := GP.Tri.slackEq hn (show t≤B n 2 by omega)
      have := ih (by omega)
      rw [sum,sum,Nat.succ_mul t];omega
  unfold rows
  change (GP.Tri.area n:ℝ)+6*(sum (GP.Tri.bottom n) (B n 2):ℝ)=_
  unfold GP.Tri.area
  exact_mod_cast aux _ (le_refl _)
theorem area3 {n : ℕ} (hn : 2≤n) :
    |10*(GP.Tri.area n:ℝ)-3*(n:ℝ)^5-60*v3*(n:ℝ)^5| ≤ 6700*(n:ℝ)^4 := by
  obtain ⟨h,lo,hi⟩ := GP.Tri.dyadic (n:=n) (by omega)
  have f := integralError false hn hi
  norm_num [d] at f
  have e : (2:ℝ)*B n 2+n=(n:ℝ)*n := by exact_mod_cast tri n
  have g := congrArg (fun z => z*(n:ℝ)^3) e
  have t := mul_le_mul_of_nonneg_left (linearLog lo) (show (0:ℝ)≤(n:ℝ)^3 by positivity)
  dsimp only at g
  rw [value3]
  apply abs_le.mpr
  constructor <;> linarith only [g,(abs_le.mp f).1,(abs_le.mp f).2,t,rowSum3 hn]

theorem cut3 {m : ℕ} (hm : 2≤m) :
    60*v3*(m:ℝ)^5+3*(m:ℝ)^5 ≤ 10*GP.Tri.area m+390*(m:ℝ)^3 := by
  apply removeError (C:=6710*(m:ℝ)^5) 4
  intro n hn
  have h : (m:ℝ)^5*(10*GP.Tri.area n) ≤
      (n:ℝ)^5*(10*GP.Tri.area m+390*(m:ℝ)^3)+(m:ℝ)^5*(10*(n:ℝ)^3) := by
    exact_mod_cast GP.Tri.between hn hm
  have a := mul_le_mul_of_nonneg_left (abs_le.mp (area3 hn)).1 (show (0:ℝ)≤(m:ℝ)^5 by positivity)
  have t := mul_le_mul_of_nonneg_left (powers hn 3) (show (0:ℝ)≤(m:ℝ)^5 by positivity)
  norm_num at t ⊢
  linarith only [a,h,t]

theorem below3 (j v : ℕ) : GP.Tri.Below j v ↔ (v:ℝ)≤j*v3 := by
  constructor
  · intro h
    apply removeError (C:=120*(j:ℝ)) 4
    intro n hn
    have H : (60*(v:ℝ)+3*j)*(n:ℝ)^5 ≤ (j:ℝ)*(10*GP.Tri.area n+390*(n:ℝ)^3) := by
      exact_mod_cast h n hn
    have a := mul_le_mul_of_nonneg_left (abs_le.mp (area3 hn)).2 (Nat.cast_nonneg (α:=ℝ) j)
    have t := mul_le_mul_of_nonneg_left (powers hn 3) (Nat.cast_nonneg (α:=ℝ) j)
    norm_num at t ⊢
    linarith only [a,H,t,show 0≤(j:ℝ)*(n:ℝ)^4 by positivity]
  intro a n hn
  have h := mul_le_mul_of_nonneg_left (cut3 hn) (Nat.cast_nonneg (α:=ℝ) j)
  have r := mul_le_mul_of_nonneg_right a (show 0≤(n:ℝ)^5 by positivity)
  exact_mod_cast (show (60*(v:ℝ)+3*j)*(n:ℝ)^5 ≤ (j:ℝ)*(10*GP.Tri.area n+390*(n:ℝ)^3) by
    linarith only [h,r])

theorem volume3 (j : ℕ) :
    GP.Tri.volume j=⌊(j:ℝ)*((1+2*Z 2-2*Z 3)/120)⌋₊ := by
  obtain ⟨h,r⟩ := GP.Tri.volumeSpec j
  change _=⌊(j:ℝ)*v3⌋₊
  apply le_antisymm (Nat.le_floor ((below3 _ _).mp h))
  exact Nat.le_of_not_gt fun t => r ((below3 _ _).mpr (Nat.le_floor_iff
    ((Nat.cast_nonneg _).trans ((below3 _ _).mp h)) |>.mp t))

end GP.Q
