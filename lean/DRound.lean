import DCurve
import DSmooth
import Short

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


theorem realElem (w : Word) (k : ℕ) :
    (elem w k:ℝ)=es (w.map (fun x : ℕ => (x:ℝ))) k := by
  induction w generalizing k with
  | nil => cases k <;> simp [elem,ext,es]
  | cons x w ih =>
    cases k with
    | zero => simp
    | succ k => rw [elemStep,List.map_cons,esC,Nat.cast_add,Nat.cast_mul,ih,ih]

theorem minBlock (w : Word) (k a : ℕ) (h : ∀ x∈w,a≤x) :
    Affine.block w.length a k≤(elem w k:ℝ) := by
  induction w generalizing k with
  | nil => cases k <;> simp [Affine.block,elem,ext]
  | cons x w ih =>
    have u (j) := ih j (fun z hz => h z (by simp [hz]))
    cases k with
    | zero => simp [Affine.block]
    | succ k =>
      rw [←esEq,List.length_cons,List.replicate_succ,esC,esEq,esEq,elemStep]
      push_cast
      exact add_le_add (u _) (mul_le_mul (by exact_mod_cast h x (by simp)) (u _)
        (by unfold Affine.block;positivity) (by positivity))

theorem flatMajor {i n a b : ℕ} {v : Word} (sz : a+b+total id v=n) (len : v.length=i)
    {A : ℝ} (eq : (n:ℝ)=((i:ℝ)+1)*A+b) (k : ℕ) :
    (elem (a::b::v) (k+2):ℝ)≤target (i+1) A b (k+1) := by
  have high (j : ℕ) : (elem (a::v) j:ℝ)≤Affine.block (i+1) A j := by
    let l := (a::v).map (fun x : ℕ => (x:ℝ))
    have L : l.length=i+1 := by simp [l,len]
    rw [realElem,←L]
    apply averageMax
    · intro x hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      positivity
    rw [L,←realElem,GP.Digits.first]
    change ((total id v+a:ℕ):ℝ)=_
    have m : (total id v:ℝ)+a+b=n := by exact_mod_cast (show total id v+a+b=n by omega)
    push_cast;linarith
  rw [elemPerm (List.Perm.swap b a v),elemStep,Nat.cast_add,Nat.cast_mul,target,mul_comm _ (b:ℝ)]
  exact add_le_add (high _) (mul_le_mul_of_nonneg_left (high _) (by positivity))

theorem slopeAt (k i : ℕ) (a : ℝ) :
    slope k i (((i:ℝ)+1)*a)=fact k*Affine.block i a k := by
  have t := normalizedBlock k i ((i:ℝ)+1)
  have e : u i*((i:ℝ)+1)=1 := by rw [mul_comm,←Nat.cast_succ];exact sUnit i
  rw [e,Affine.block,one_pow,mul_one,Nat.factorial_succ,Nat.cast_mul,pow_succ] at t
  have v := congrArg (Nat.cast (R:=ℝ)) (Nat.succ_mul_choose_eq i k)
  push_cast at t v
  have b : prodP k (u i)*((i:ℝ)+1)^k=k.factorial*(i.choose k:ℝ) := by
    apply mul_right_cancel₀ (show (i:ℝ)+1≠0 by positivity)
    linear_combination -t - (k.factorial:ℝ)*v
  rw [slope,mul_pow,show ∀ x y z w : ℝ, x*y*(z*w)=x*z*y*w by intros;ring,b]
  unfold fact K Affine.block
  rw [Nat.factorial_succ (k+1),Nat.factorial_succ k]
  push_cast
  ring

theorem powGap (m : ℕ) {x y n : ℝ} (l : 0≤x) (h : x≤y) (u : y≤n) :
    y^(m+1)-x^(m+1)≤((m:ℝ)+1)*n^m*(y-x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have t := mul_le_mul_of_nonneg_left ih l
    have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (l.trans h) u (m+1)) (sub_nonneg.mpr h)
    have z := mul_le_mul_of_nonneg_left (sub_nonneg.mpr (h.trans u))
      (show 0≤((m:ℝ)+1)*n^m*(y-x) from
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (l.trans (h.trans u)) _)) (sub_nonneg.mpr h))
    push_cast
    rw [pow_succ y (m+1),pow_succ x (m+1),pow_succ n m]
    rw [pow_succ n m] at g
    linarith only [t,g,z]

end GP.All
