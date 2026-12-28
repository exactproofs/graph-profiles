import QCoeff

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


theorem bin6 (n : ℕ) :
    720*(B (n+1) 6:ℝ) = (n:ℝ)^6-9*(n:ℝ)^5+25*(n:ℝ)^4-15*(n:ℝ)^3-26*(n:ℝ)^2+24*n := by
  have a : 120*(B (n+1) 5:ℝ)+5*(n:ℝ)^4+6*n=(n:ℝ)^5+5*(n:ℝ)^3+5*(n:ℝ)^2 := by
    exact_mod_cast GP.Tri.bin5 n
  have b : 24*(B n 4:ℝ)+6*(n:ℝ)^3+6*n=(n:ℝ)^4+11*(n:ℝ)^2 := by
    exact_mod_cast GP.Tri.bin4 n
  have c : (B (n+1) 5:ℝ)=B n 5+(B n 4:ℝ) := by exact_mod_cast pascal n 4
  have r : 6*(B (n+1) 6:ℝ)=((n:ℝ)+1)*B n 5 := by exact_mod_cast point n 5
  linarith only [r,a,b,c,congrArg (fun z => z*(n:ℝ)) a,congrArg (fun z => z*(n:ℝ)) b,
    congrArg (fun z => z*(n:ℝ)) c]
theorem poly4 {n : ℕ} (hn : 2≤n) :
    |24*(F n 4:ℝ)+rows true n (B n 2)-(n:ℝ)^6/6+3*(n:ℝ)^5/2| ≤ 50*(n:ℝ)^4 := by
  have w : (F n 4:ℝ)+sum (bottom n) (B n 2)=5*(B (n+1) 6:ℝ)+B n 2+1 := by exact_mod_cast widths hn
  have e : (2:ℝ)*B n 2+n=(n:ℝ)*n := by exact_mod_cast tri n
  have b := powers hn 1
  have c := powers hn 2
  have f := powers hn 3
  norm_num at b c f
  have p : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  change |24*(F n 4:ℝ)+24*(sum (bottom n) (B n 2):ℝ)-_+_| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [e,w,bin6 n,p,b,c,f]
theorem asym4 {n h : ℕ} (hn : 2≤n) (hi : n<2^(h+1)) :
    |48*(F n 4:ℝ)+2*(n:ℝ)^5-48*v4*(n:ℝ)^6| ≤ 1440*(n:ℝ)^4*((h:ℝ)+1) := by
  have t := integralError true hn hi
  norm_num [d] at t
  have p := mul_nonneg (show (0:ℝ)≤(n:ℝ)^4 by positivity) (Nat.cast_nonneg (α:=ℝ) h)
  have e := congrArg (fun z => z*(n:ℝ)^6) value4
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp (poly4 hn)).1,(abs_le.mp (poly4 hn)).2,
    (abs_le.mp t).1,(abs_le.mp t).2,e,p]
theorem nonneg4 : 0≤v4 := by
  apply removeError (C:=30) 5
  intro n hn
  obtain ⟨h,lo,hi⟩ := GP.Tri.dyadic (n:=n) (by omega)
  have t := mul_le_mul_of_nonneg_left (linearLog lo) (show (0:ℝ)≤(n:ℝ)^4 by positivity)
  norm_num
  linarith only [t,(abs_le.mp (asym4 hn hi)).2,Nat.cast_nonneg (α:=ℝ) (F n 4),
    show (0:ℝ)≤(n:ℝ)^5 by positivity]
end GP.Q
