import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

noncomputable section
namespace GP.Affine

/- ABase -/
section
structure Relation where
  edge : Nat → Nat → Bool
  sym : ∀ a b, edge a b=edge b a
  irr : ∀ a, edge a a=false

def choose2 (n : ℝ) := n*(n-1)/2
def ref2 (s a b : ℝ) := choose2 s*a^2+s*a*b
def block (s : ℕ) (a : ℝ) (r : ℕ) : ℝ := s.choose r * a^r
def target (s : ℕ) (a b : ℝ) (k : ℕ) := block s a (k+1)+block s a k*b

abbrev Cell := Nat × ℝ
abbrev Pop := List Cell
def OK (w : Pop) := ∀ p∈w, 0≤p.2

def add (w : Pop) (f : Cell → ℝ) := (w.map (fun p => p.2*f p)).sum
def mass (w : Pop) := add w (fun _ => 1)
variable (R : Relation)
def near (w : Pop) (p : Cell) := w.filter (fun q => R.edge p.1 q.1)
def walk (F : Pop → ℝ) : Pop → ℝ
  | [] => 0
  | x::w => walk F w + x.2 * F (near R w x)
def num (w : Pop) : Nat → ℝ
  | 0 => 1
  | d+1 => walk R (fun v => num v d) w
@[simp] theorem num_step (w : Pop) (x : Cell) (d : Nat) :
    num R (x::w) (d+1)=num R w (d+1)+x.2*num R (near R w x) d := rfl
@[simp] theorem num_nil (d : Nat) : num R [] (d+1)=0 := rfl
@[simp] theorem num_zero (w : Pop) : num R w 0=1 := rfl
@[simp] theorem add_cons (x : Cell) (w : Pop) (f : Cell → ℝ) :
    add (x::w) f=x.2*f x+add w f := by simp [add]
@[simp] theorem mass_cons (x : Cell) (w : Pop) : mass (x::w)=x.2+mass w := by simp [mass]
@[simp] theorem add_nil (f : Cell → ℝ) : add [] f=0 := rfl
@[simp] theorem mass_nil : mass []=0 := rfl

theorem num_one (w : Pop) : num R w 1=mass w := by
  induction w with
  | nil => rfl
  | cons x w h => rw [num_step R _ _ 0,num_zero,mass_cons,mul_one,h,add_comm]
theorem ok_tail {w : Pop} {x : Cell} (h : OK (x::w)) : OK w :=
  fun p hp => h p (by simp [hp])
theorem ok_near {w : Pop} (h : OK w) (x : Cell) : OK (near R w x) :=
  fun p hp => h p (List.mem_filter.mp hp).1

theorem num_pos {w : Pop} (h : OK w) (d : Nat) : 0 ≤ num R w d := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    induction w with
    | nil => simp
    | cons x w g =>
      rw [num_step]
      exact add_nonneg (g (ok_tail h)) (mul_nonneg (h _ (by simp)) (ih (ok_near R (ok_tail h) x)))
end

/- AIncidence -/
section
variable (R : Relation)
theorem lin (w : Pop) (f g : Cell → ℝ) (a b : ℝ) :
    add w (fun p => a*f p+b*g p)=a*add w f+b*add w g := by
  induction w with
  | nil => simp
  | cons x w h => rw [add_cons,add_cons,add_cons,h];ring

theorem monoAdd {w : Pop} (h : OK w) {f g : Cell → ℝ}
    (l : ∀ p∈w, f p≤g p) : add w f ≤ add w g := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [add_cons,add_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (l x (by simp)) (h x (by simp)))
      (ih (ok_tail h) (fun p hp => l p (by simp [hp])))

theorem swapAdd (w u : Pop) (f : Cell → Cell → ℝ) :
    add w (fun x => add u (f x))=add u (fun y => add w (fun x => f x y)) := by
  induction w with
  | nil => simp [add]
  | cons x w h =>
    simp only [add_cons,h]
    simpa only [one_mul] using (lin u (f x) (fun y => add w (fun a => f a y)) x.2 1).symm

theorem filterSum (w : Pop) (F : Cell → Bool) (f : Cell → ℝ) :
    add (w.filter F) f = add w (fun y => if F y then f y else 0) := by
  induction w with
  | nil => rfl
  | cons x w h =>
    cases h1 : F x <;> simp [List.filter_cons,h1,h]

theorem nearComm (w : Pop) (x y : Cell) :
    near R (near R w x) y=near R (near R w y) x := by
  simp only [near,List.filter_filter]
  congr 1;funext p;exact Bool.and_comm _ _

theorem nearSelf (w : Pop) (x : Cell) : near R (x::w) x=near R w x := by
  simp [near,List.filter_cons,R.irr]

def star (w : Pop) (f : Cell → ℝ) (k : Nat) :=
  add w (fun p => f p*num R (near R w p) k)

theorem starCons (w : Pop) (x : Cell) (f : Cell → ℝ) (k : Nat) :
    star R (x::w) f (k+1)=star R w f (k+1)+
      x.2*(f x*num R (near R w x) (k+1)+star R (near R w x) f k) := by
  unfold star
  rw [add_cons,nearSelf]
  let g := fun p : Cell => if R.edge x.1 p.1 then f p*num R (near R (near R w x) p) k else 0
  have gval : add w g=add (near R w x) (fun p => f p*num R (near R (near R w x) p) k) :=
    (filterSum w _ _).symm
  have p : (fun y => f y*num R (near R (x::w) y) (k+1))=
      fun y => 1*(f y*num R (near R w y) (k+1))+x.2*g y := by
    funext y
    have e : near R (x::w) y = if R.edge x.1 y.1 then x::near R w y else near R w y := by
      simp only [near,List.filter_cons,R.sym y.1 x.1]
    rw [e];unfold g
    split
    · rw [num_step,nearComm R w y x];ring
    · ring
  rw [p,lin w (fun y => f y*num R (near R w y) (k+1)) g,gval]
  ring

theorem starOne (w : Pop) (k : Nat) :
    add w (fun p => num R (near R w p) k)=((k:ℝ)+1)*num R w (k+1) := by
  suffices H : star R w (fun _ => 1) k=((k:ℝ)+1)*num R w (k+1) by
    simpa only [star,one_mul] using H
  induction k generalizing w with
  | zero => simp [star,num_one,mass]
  | succ k h =>
    induction w with
    | nil => simp [star]
    | cons x w ih => rw [starCons,ih,h,num_step];push_cast;ring

theorem picked {w : Pop} (ok : OK w) (F : Cell → Bool) (k : Nat) :
    star R w (fun p => if F p then 1 else 0) k ≤ (k:ℝ)*num R w (k+1)+num R (w.filter F) (k+1) := by
  induction k generalizing w with
  | zero =>
    simp only [star,num_zero,mul_one,Nat.cast_zero,zero_mul,zero_add,num_one,mass,filterSum]
    exact le_rfl
  | succ k h =>
    induction w with
    | nil => simp [star]
    | cons x w ih =>
      have wt := ok x (by simp)
      have main := ih (ok_tail ok)
      have aux := h (ok_near R (ok_tail ok) x)
      rw [starCons,num_step,List.filter_cons]
      push_cast at *
      split
      · have e : near R (w.filter F) x = (near R w x).filter F := by
          simp only [near,List.filter_filter];congr 1;funext p;exact Bool.and_comm _ _
        rw [num_step,e]
        linarith only [main,mul_le_mul_of_nonneg_left aux wt]
      · have q : star R (near R w x) (fun p => if F p then 1 else 0) k ≤
            ((k:ℝ)+1)*num R (near R w x) (k+1) := by
          rw [←starOne]
          apply monoAdd (ok_near R (ok_tail ok) x)
          intro p _
          dsimp only
          split
          · simp
          · rw [zero_mul];exact num_pos R (ok_near R (ok_near R (ok_tail ok) x) p) _
        linarith only [main,mul_le_mul_of_nonneg_left q wt]

theorem combined {w : Pop} (ok : OK w) (k : Nat) :
    add w (fun p => mass (near R w p)*num R (near R w p) k) ≤
      (k:ℝ)*num R w (k+1)*mass w+((k:ℝ)+2)*num R w (k+2) := by
  let f := fun (x y : Cell) => if R.edge y.1 x.1 then num R (near R w x) k else (0:ℝ)
  have ex (x : Cell) : mass (near R w x)*num R (near R w x) k=add w (f x) := by
    let r := num R (near R w x) k
    have e : add (near R w x) (fun _ => r)=mass (near R w x)*r := by
      generalize near R w x=v
      induction v with
      | nil => simp
      | cons p v ih => rw [add_cons,mass_cons,ih];ring
    change mass _ * r=_
    rw [←e]
    unfold near
    rw [filterSum]
    congr 1;funext y
    simp [f,r,R.sym y.1 x.1]
  simp_rw [ex]
  rw [swapAdd]
  let a := (k:ℝ)*num R w (k+1)
  have z : add w (fun y => add w (fun x => f x y)) ≤
      add w (fun y => a*1+1*num R (near R w y) (k+1)) := by
    apply monoAdd ok
    intro p _
    have h := picked R ok (fun y => R.edge p.1 y.1) k
    simpa [f, star, a,near,ite_mul] using h
  apply le_trans z
  rw [lin w (fun _ => 1) (fun y => num R (near R w y) (k+1)),starOne]
  unfold a mass;push_cast;exact le_of_eq (by ring)

def full (R : Relation) : Pop → Prop
 | [] => True
 | p::w => near R w p=w ∧ full R w
theorem shuffle {v w : Pop} (p : v.Perm w) (k : ℕ) : num R v k = num R w k := by
  induction k generalizing v w with
  | zero => rfl
  | succ k ih =>
    induction p with
    | nil => rfl
    | cons x q g => rw [num_step,num_step,g];unfold near;rw [ih (q.filter (fun y => R.edge x.1 y.1))]
    | trans _ _ g h => exact g.trans h
    | swap x y v =>
      rw [num_step,num_step,num_step,num_step]
      have e : near R (x::v) y=if R.edge x.1 y.1 then x::near R v y else near R v y := by
        simp only [near,List.filter_cons,R.sym y.1 x.1]
      have f : near R (y::v) x=if R.edge x.1 y.1 then y::near R v x else near R v x := by
        simp only [near,List.filter_cons]
      rw [e,f];split
      · cases k with
        | zero => simp only [num_zero];ring
        | succ k => rw [num_step,num_step,nearComm R v y x];ring
      ring

theorem separate (w : Pop) :
    full R w ∨ ∃ x y t, w.Perm (x::y::t) ∧ R.edge x.1 y.1=false := by
  classical
  induction w with
  | nil => exact .inl trivial
  | cons p w ih =>
    rcases ih with g|⟨x,y,t,h,z⟩
    · by_cases yes : ∀ q∈w, R.edge p.1 q.1=true
      · exact .inl ⟨List.filter_eq_self.mpr yes,g⟩
      right
      by_contra no
      apply yes
      intro q hq
      cases h : R.edge p.1 q.1 with
      | true => rfl
      | false => exact False.elim (no ⟨p,q,_,List.Perm.cons p (List.perm_cons_erase hq),h⟩)
    exact .inr ⟨x,y,p::t,(List.Perm.cons _ h).trans ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _))),z⟩

theorem formula (w : Pop) {i j : Nat} (edge : R.edge i j=false)
    (x y : ℝ) (k : Nat) :
    num R ((i,x)::(j,y)::w) (k+1) = num R w (k+1) +
      y*num R (near R w (j,0)) k + x*num R (near R w (i,0)) k := by
  rw [num_step,num_step]
  simp [near,List.filter_cons,edge]

def evalR (p : ℝ × ℝ) (t : ℝ) := p.1 + t*p.2

theorem hit (w : List (ℝ × ℝ)) (h : ∀ p∈w, 0<p.1) :
    (∀ p∈w, 0≤p.2) ∨ ∃ t : ℝ, 0<t ∧ (∀ p∈w, 0≤evalR p t) ∧ ∃ p∈w, evalR p t=0 := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have hp := h p (by simp)
    have hw : ∀ q∈w, 0<q.1 := fun q e => h q (by simp [e])
    have cut (neg : p.2<0) :
        0<p.1/(-p.2) ∧ evalR p (p.1/(-p.2))=0 := by
      refine ⟨div_pos hp (by linarith),?_⟩
      unfold evalR
      field_simp [ne_of_lt neg]
    rcases ih hw with good|⟨t,ht,valid,touch⟩
    · by_cases s : 0≤p.2
      · left; intro q hq;rcases List.mem_cons.mp hq with rfl|e
        · exact s
        exact good _ e
      right
      obtain ⟨u,v⟩ := cut (lt_of_not_ge s)
      refine ⟨_,u,?_,p,by simp,v⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|e
      · exact le_of_eq v.symm
      exact add_nonneg (hw q e).le (mul_nonneg u.le (good q e))
    right
    by_cases already : 0≤evalR p t
    · obtain ⟨q,hq,eq⟩ := touch
      refine ⟨t,ht,?_,q,by simp [hq],eq⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|e
      · exact already
      exact valid r e
    unfold evalR at already
    have neg : p.2<0 := lt_of_not_ge (fun e => already (add_nonneg hp.le (mul_nonneg ht.le e)))
    obtain ⟨u,v⟩ := cut neg
    refine ⟨_,u,?_,p,by simp,v⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · exact le_of_eq v.symm
    by_cases z : 0≤q.2
    · exact add_nonneg (hw q e).le (mul_nonneg u.le z)
    have step : p.1/(-p.2) ≤ t := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (valid q e).trans (add_le_add_left (mul_le_mul_of_nonpos_right step (le_of_not_ge z)) q.1)

theorem direction (a b c d : ℝ) :
    ∃ h j : ℝ, (h≠0 ∨ j≠0) ∧ a*h+b*j=0 ∧ c*h+d*j≤0 := by
  obtain ⟨h,j,ne,e⟩ : ∃ h j : ℝ, (h≠0 ∨ j≠0) ∧ a*h+b*j=0 := by
    by_cases z : a=0
    · exact ⟨1,0,by simp,by simp [z]⟩
    exact ⟨-b,a,.inr z,by ring⟩
  rcases le_total (c*h+d*j) 0 with l|l
  · exact ⟨h,j,ne,e,l⟩
  exact ⟨-h,-j,by simpa using ne,by linarith,by linarith⟩

theorem boundaryHit {x y a b h j : ℝ} (xp : 0<x) (yp : 0<y) (bp : 0<b) (dp : b<a)
    (ne : h≠0 ∨ j≠0) :
    ∃ t : ℝ, 0<t ∧ 0≤x+t*h ∧ 0≤y+t*j ∧
      0≤b+t*(h+j) ∧ b+t*(h+j)≤a ∧
      (x+t*h=0 ∨ y+t*j=0 ∨ b+t*(h+j)=0 ∨ b+t*(h+j)=a) := by
  have g := hit [(x,h),(y,j),(b,h+j),(a-b,-(h+j))] (by simp [xp,yp,bp,sub_pos.mpr dp])
  rcases g with g|⟨t,ht,u,v⟩
  · simp at g; rcases ne with e|e <;> exfalso <;> apply e <;> linarith
  simp [evalR] at u v
  refine ⟨t,ht,u.1,u.2.1,u.2.2.1,by linarith,?_⟩
  rcases v with g|g|g|g
  · exact .inl g
  · exact .inr (.inl g)
  · exact .inr (.inr (.inl g))
  exact .inr (.inr (.inr (by linarith)))
end

/- AEnds -/
section
variable (R : Relation)
theorem linearMM {w : Pop} (ok : OK w) (h : ℝ) (k : ℕ) :
    2*((k:ℝ)+1)*h*num R w (k+1)-h^2*num R w k ≤
      mass w*num R w (k+1)+k*((k:ℝ)+2)*num R w (k+2) := by
  induction k generalizing w with
  | zero =>
    simp [num_one]; nlinarith [sq_nonneg (mass w-h)]
  | succ k ih =>
    let f := fun j p => num R (near R w p) j
    have g : add w (fun p => (2*((k:ℝ)+1)*h)*f (k+1) p+(-h^2)*f k p) ≤
        add w (fun p => 1*(mass (near R w p)*f (k+1) p)+(k*((k:ℝ)+2))*f (k+2) p) := by
      apply monoAdd ok
      intro x _
      unfold f;rw [one_mul,neg_mul,←sub_eq_add_neg]
      exact ih (ok_near R ok x)
    rw [lin w (f (k+1)) (f k),lin w (fun p => mass (near R w p)*f (k+1) p) (f (k+2))] at g
    unfold f at g
    rw [starOne,starOne,starOne] at g
    have t := combined R ok (k+1)
    push_cast at g t ⊢
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(k:ℝ)+1 by positivity)
    linarith only [g,t]

theorem ratio {w : Pop} (ok : OK w) {a : ℝ} (p : 0≤a) (k : ℕ)
    (h : k*a≤mass w)
    (e : 2*num R w 2 = mass w*(mass w-a)) :
    (mass w-k*a)*num R w k ≤ ((k:ℝ)+1)*num R w (k+1) := by
  induction k with
  | zero => simp [num_one]
  | succ k ih =>
    cases k with
    | zero => norm_num [num_one];linarith
    | succ k =>
      let j : ℕ := k+1
      have l : 0≤mass w-j*a := by push_cast at h;unfold j;push_cast;linarith
      have f := mul_le_mul_of_nonneg_left (ih (sub_nonneg.mp l)) l
      have u := linearMM R ok (mass w-j*a) j
      change (mass w-((j+1:ℕ):ℝ)*a)*num R w (j+1) ≤ (((j+1:ℕ):ℝ)+1)*num R w (j+2)
      rw [Nat.cast_add,Nat.cast_one]
      apply le_of_mul_le_mul_left _ (show 0<(j:ℝ) by unfold j;positivity)
      linarith only [f,u]

theorem bc {s k : ℕ} (a : ℝ) (le : k≤s) :
    ((k:ℝ)+1)*block s a (k+1) = ((s:ℝ)-k)*a*block s a k := by
  have t := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq s k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le] at t
  push_cast at t
  unfold block;rw [pow_succ]
  linarith only [congrArg (fun x => x*a^k*a) t]
theorem endBound {w : Pop} {s : ℕ} {a : ℝ} (ok : OK w) (p : 0≤a)
    (n : mass w=s*a) (e : num R w 2=choose2 s*a^2) (r : ℕ) :
    block s a r ≤ num R w r := by
  induction r with
  | zero => simp [block]
  | succ r ih =>
    by_cases small : s < r+1
    · simpa [block,Nat.choose_eq_zero_of_lt small] using num_pos R ok (r+1)
    have t : (r:ℝ)≤s := by exact_mod_cast (show r≤s by omega)
    have f : (r:ℝ)*a≤mass w := by rw [n];gcongr
    have g := ratio R ok p r f (by rw [n,e];unfold choose2;ring)
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr f)
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(r:ℝ)+1 by positivity)
    rw [bc a (by omega : r≤s)]
    rw [n] at g h
    linarith only [g,h]

theorem ends {w : Pop} {s : ℕ} {a b : ℝ} (ok : OK w) (p : 0<a)
    (n : mass w=s*a+b) (e : num R w 2=ref2 s a b) (bd : b=0 ∨ b=a) (k : ℕ) :
    target s a b k ≤ num R w (k+1) := by
  rcases bd with rfl|rfl
  · rw [add_zero] at n
    simp only [ref2,mul_zero,add_zero] at e
    simpa [target] using endBound R ok p.le n e (k+1)
  have n' : mass w=((s+1:ℕ):ℝ)*b := by push_cast;linarith
  have e' : num R w 2=choose2 ((s+1:ℕ):ℝ)*b^2 := by rw [e];unfold ref2 choose2;push_cast;ring
  have eq : target s b b k=block (s+1) b (k+1) := by
    unfold target block;rw [Nat.choose_succ_succ,pow_succ];push_cast;ring
  rw [eq]; exact endBound R ok p.le n' e' _
end

/- AElem -/
section
def es : List ℝ → ℕ → ℝ
  | _, 0 => 1
  | [], _+1 => 0
  | x::w, k+1 => es w (k+1)+x*es w k
@[simp] theorem es0 (w : List ℝ) : es w 0=1 := by cases w <;> rfl
@[simp] theorem esnil (k : ℕ) : es [] (k+1)=0 := rfl
theorem esC (x : ℝ) (w : List ℝ) (k : ℕ) : es (x::w) (k+1)=es w (k+1)+x*es w k := rfl
theorem esPerm {v w : List ℝ} (p : v.Perm w) (k : ℕ) : es v k=es w k := by
  induction p generalizing k with
  | nil => rfl
  | cons x _ g => cases k with
    | zero => simp
    | succ k => rw [esC,esC,g,g]
  | trans _ _ g h => exact (g k).trans (h k)
  | swap x y v =>
    cases k with
    | zero => simp
    | succ k =>
      rw [esC,esC,esC,esC]
      cases k with
      | zero => simp;ring
      | succ k => rw [esC,esC];ring

theorem esZero (w : List ℝ) (k : ℕ) : es (0::w) k=es w k := by
  cases k with
  | zero => simp
  | succ k => rw [esC];ring

theorem esNN {w : List ℝ} (p : ∀ x∈w, 0≤x) (k : ℕ) : 0≤es w k := by
  induction w generalizing k with
  | nil => cases k <;> simp
  | cons x v ih =>
    cases k with
    | zero => simp
    | succ k =>
      have q := ih (fun y hy => p y (by simp [hy]))
      rw [esC]
      exact add_nonneg (q _) (mul_nonneg (p _ (by simp)) (q _))

theorem esPos {w : List ℝ} (p : ∀ x∈w, 0<x) (k : ℕ) (l : k≤w.length) : 0<es w k := by
  induction w generalizing k with
  | nil => simp at l; simp [l]
  | cons x v ih =>
    cases k with
    | zero => simp
    | succ k =>
      have q : ∀ y∈v, 0<y := fun y hy => p y (by simp [hy])
      rw [esC];simp only [List.length_cons] at l
      exact add_pos_of_nonneg_of_pos (esNN (fun y hy => (q y hy).le) _) (mul_pos (p _ (by simp)) (ih q k (by omega)))

theorem esEq (a : ℝ) (n k : ℕ) : es (List.replicate n a) k = block n a k := by
  induction n generalizing k with
  | zero => cases k <;> simp [block]
  | succ n ih =>
    cases k with
    | zero => simp [block]
    | succ k =>
      rw [List.replicate_succ,esC,ih,ih]; unfold block
      rw [Nat.choose_succ_succ,pow_succ];push_cast;ring

theorem pairSq (v : List ℝ) :
    es v 1 ^ 2 - 2*es v 2 = (v.map (·^2)).sum := by
  induction v with
  | nil => norm_num [es]
  | cons x v ih =>
    rw [esC _ _ 0,esC _ _ 1,es0,List.map_cons,List.sum_cons,←ih];ring
theorem squares (v : List ℝ) (d : ℝ) :
    0 ≤ es v 1^2 - 2*es v 2 - 2*d*es v 1 + v.length*d^2 := by
  induction v with
  | nil => norm_num [es]
  | cons x v ih =>
    rw [esC _ _ 0,esC _ _ 1,es0,List.length_cons];push_cast
    linarith only [ih,sq_nonneg (x-d)]

theorem esBound {v : List ℝ} {a : ℝ} (p : ∀ x∈v, 0≤x) (ha : a∈v) : a ≤ es v 1 := by
  classical
  have pm := List.perm_cons_erase ha
  have z : ∀ y∈v.erase a, 0≤y := fun y hy => p y (pm.mem_iff.mpr (by simp [hy]))
  rw [esPerm pm,esC,es0];linarith [esNN z 1]
end

/- AMin -/
section
theorem coordinates (m k : ℕ) :
    Continuous (fun f : Fin m → ℝ => es (List.ofFn f) k) := by
  induction m generalizing k with
  | zero => simp [List.ofFn_zero];exact continuous_const
  | succ m ih =>
    cases k with
    | zero => simp;exact continuous_const
    | succ k =>
      have c : Continuous (fun f : Fin (m+1) → ℝ => fun i : Fin m => f i.succ) :=
        continuous_pi fun i => continuous_apply i.succ
      simp only [List.ofFn_succ,esC]
      exact ((ih (k+1)).comp c).add ((continuous_apply _).mul ((ih k).comp c))

def Feasible (n e : ℝ) (v : List ℝ) :=
  (∀ x∈v, 0≤x) ∧ es v 1=n ∧ es v 2=e
def Best (r : ℕ) (n e : ℝ) (v : List ℝ) :=
  ∀ w : List ℝ, w.length=v.length → Feasible n e w → es v r≤es w r

theorem toBox (n e : ℝ) (m : ℕ) (f : Fin m → ℝ) :
    Feasible n e (List.ofFn f) ↔
      f∈(Set.Icc (0:Fin m → ℝ) (fun _ => n) ∩ {g | es (List.ofFn g) 1=n}) ∩
        {g | es (List.ofFn g) 2=e} := by
  constructor
  · rintro ⟨p,h,q⟩
    have mem (i : Fin m) : f i ∈ List.ofFn f := (List.mem_ofFn _ _).mpr ⟨i,rfl⟩
    exact ⟨⟨⟨fun i => p _ (mem i),fun i => (esBound p (mem i)).trans h.le⟩,h⟩,q⟩
  rintro ⟨⟨⟨lo,_⟩,h⟩,q⟩
  refine ⟨?_,h,q⟩
  intro x hx
  obtain ⟨i,rfl⟩ := (List.mem_ofFn _ _).mp hx
  exact lo i

theorem cheapest {n e : ℝ} (m r : ℕ) (v : List ℝ) (len : v.length=m) (hv : Feasible n e v) :
    ∃ w, w.length=m ∧ Feasible n e w ∧ Best r n e w ∧ es w r≤es v r := by
  let S := (Set.Icc (0:Fin m → ℝ) (fun _ => n) ∩ {g | es (List.ofFn g) 1=n}) ∩
        {g | es (List.ofFn g) 2=e}
  have compact : IsCompact S :=
    (isCompact_Icc.inter_right (isClosed_eq (coordinates m 1) continuous_const)).inter_right
      (isClosed_eq (coordinates m 2) continuous_const)
  have ex (w : List ℝ) (l : w.length=m) : ∃ f : Fin m → ℝ, List.ofFn f=w := by
    rw [←l];exact ⟨w.get,List.ofFn_get _⟩
  obtain ⟨f,eq⟩ := ex v len
  have yes : f∈S := (toBox n e m f).mp (by rwa [eq])
  obtain ⟨g,hg,h⟩ := compact.exists_isMinOn ⟨f,yes⟩ (coordinates m r).continuousOn
  have best : Best r n e (List.ofFn g) := by
    intro w l hw
    rw [List.length_ofFn] at l
    obtain ⟨u,hu⟩ := ex w l
    rw [←hu]
    exact h ((toBox n e m u).mp (by rwa [hu]))
  exact ⟨List.ofFn g,List.length_ofFn _,(toBox n e m g).mpr hg,best,best v (by simpa using len) hv⟩
end

/- ATriple -/
section
open Filter Topology
theorem improve {x y z : ℝ} (xy : y<x) (yz : z≤y) (zp : 0<z) :
    ∃ a b c : ℝ, 0<a ∧ 0<b ∧ 0<c ∧
      a+b+c=x+y+z ∧ a*b+(a+b)*c=x*y+(x+y)*z ∧ a*b*c<x*y*z := by
  let S := fun t : ℝ => x+y+t
  let P := fun t : ℝ => x*y+(x+y-z)*t+t^2
  let D := fun t : ℝ => S t^2-4*P t
  have pos : 0<D 0 := by unfold D S P;linarith only [sq_pos_of_pos (sub_pos.mpr xy)]
  have ct : Continuous D := by unfold D P S;fun_prop
  have ok : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<D t :=
    ((ct.continuousAt.eventually (lt_mem_nhds pos))).filter_mono nhdsWithin_le_nhds
  have tp' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have tz' : ∀ᶠ t in 𝓝 (0:ℝ), t<z := gt_mem_nhds zp
  obtain ⟨t,dt,tp,tz⟩ := (ok.and (tp'.and (tz'.filter_mono nhdsWithin_le_nhds))).exists
  change 0<t at tp
  change t<z at tz
  have sp : 0<S t := by unfold S;linarith
  have pp : 0<P t := by
    unfold P
    have h1 := show 0<x+y-z by linarith
    have h2 := show 0<x by linarith
    have h3 := show 0<y by linarith
    positivity
  have ss : Real.sqrt (D t)<S t := (Real.sqrt_lt' sp).mpr (by unfold D;linarith)
  let a := (S t+Real.sqrt (D t))/2
  let b := (S t-Real.sqrt (D t))/2
  have sum : a+b=x+y+t := by unfold a b S;ring
  have mul : a*b=x*y+(x+y-z)*t+t^2 := by
    have sq := Real.sq_sqrt dt.le
    unfold a b;unfold D P at sq ⊢
    linear_combination -sq / 4
  refine ⟨a,b,z-t,by unfold a;positivity,div_pos (sub_pos.mpr ss) (by norm_num),sub_pos.mpr tz,?_,?_,?_⟩
  · rw [sum];ring
  · rw [sum,mul];ring
  rw [mul]
  have u := mul_nonneg (mul_nonneg (sub_nonneg.mpr (yz.trans xy.le)) (sub_nonneg.mpr yz)) tp.le
  have v := mul_nonneg (show 0≤x+y-2*z by linarith) (sq_nonneg t)
  linarith only [u,v,pow_pos tp 3]

theorem triple (x y z : ℝ) (v : List ℝ) (k : ℕ) :
    es (x::y::z::v) (k+3)=es v (k+3)+(x+y+z)*es v (k+2)+
       (x*y+(x+y)*z)*es v (k+1)+x*y*z*es v k := by
  simp only [esC];ring

theorem badTriple {n e x y z : ℝ} {w v : List ℝ} {k : ℕ}
    (p : w.Perm (x::y::z::v)) (pos : ∀ t∈w, 0<t)
    (len : k+3 ≤ w.length) (h : Feasible n e w) (g : Best (k+3) n e w)
    (xy : y<x) (yz : z≤y) : False := by
  obtain ⟨a,b,c,pa,pb,pc,s,m,t⟩ := improve xy yz (pos z (p.mem_iff.mpr (by simp)))
  have vp : ∀ t∈v, 0<t := fun t ht => pos t (p.mem_iff.mpr (by simp [ht]))
  have hv : Feasible n e (a::b::c::v) := by
    refine ⟨?_,?_,?_⟩
    · intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl|rfl|rfl|u
      · exact pa.le
      · exact pb.le
      · exact pc.le
      exact (vp _ u).le
    · rw [←h.2.1,esPerm p];norm_num [es];linarith only [s]
    rw [←h.2.2,esPerm p];norm_num [es];linarith only [m,congrArg (fun r => r*es v 1) s]
  rw [p.length_eq] at len
  simp only [List.length_cons] at len
  have l := g _ (by rw [p.length_eq];rfl) hv
  rw [esPerm p,triple,triple,s,m] at l
  linarith only [l,mul_lt_mul_of_pos_right t (esPos vp k (by omega))]
end

/- AFace -/
section
theorem peel (w : List ℝ) (hw : w≠[]) :
    ∃ z t, w.Perm (z::t) ∧ ∀ x∈t, z≤x := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases h : w=[]
    · subst w;exact ⟨a,[],List.Perm.refl _,by simp⟩
    obtain ⟨b,t,p,l⟩ := ih h
    rcases le_total a b with ab|ba
    · refine ⟨a,b::t,List.Perm.cons _ p,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|u
      · exact ab
      exact ab.trans (l _ u)
    exact ⟨b,a::t,(List.Perm.cons _ p).trans (List.Perm.swap _ _ _),
      fun x hx => by rcases List.mem_cons.mp hx with rfl|u;exact ba;exact l _ u⟩

theorem same (x : ℝ) (v : List ℝ) (h : ∀ y∈v, y=x) : v=List.replicate v.length x := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have t := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons,List.replicate_succ]
    exact congrArg₂ List.cons (h a (by simp)) t

theorem shape {w : List ℝ} {n e : ℝ} {k : ℕ} (p : ∀ t∈w, 0<t)
    (len : k+3 ≤ w.length) (h : Feasible n e w) (g : Best (k+3) n e w) :
    ∃ (x z : ℝ) (m : ℕ), w.Perm (z::List.replicate m x) ∧ 0<z ∧ z≤x := by
  classical
  obtain ⟨z,t,a,l⟩ := peel w (by intro eq;rw [eq] at len;simp at len)
  cases t with
  | nil => rw [a.length_eq] at len;simp at len
  | cons x v =>
    have zx := l x (by simp)
    refine ⟨x,z,(x::v).length,?_,p z (a.mem_iff.mpr (by simp)),zx⟩
    have eq : ∀ y∈v, y=x := by
      intro y hy
      have q : w.Perm (x::y::z::v.erase y) :=
        a.trans ((List.Perm.cons z (List.Perm.cons x (List.perm_cons_erase hy))).trans
          ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))))
      rcases lt_trichotomy y x with lt|eq|gt
      · exact False.elim (badTriple q p len h g lt (l _ (by simp [hy])))
      · exact eq
      exact False.elim (badTriple (q.trans (List.Perm.swap _ _ _)) p len h g gt zx)
    rw [List.length_cons,List.replicate_succ,←same x v eq]
    exact a

theorem identify {s m : ℕ} {a b x z : ℝ} (p : 0<a) (lo : 0<b) (hi : b<a)
    (sz : s≤m) (sp : 1≤s) (q : 0<z) (l : z≤x)
    (n : m*x+z=s*a+b) (e : m*x^2+z^2=s*a^2+b^2) :
    m=s ∧ x=a ∧ z=b := by
  have t : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have ss : (s:ℝ)≤m := by exact_mod_cast sz
  have ml : (m:ℝ)*(m*x^2+z^2) ≤ (m*x+z)^2 := by
    linarith only [mul_nonneg (t.le.trans ss) (mul_nonneg q.le (show 0≤2*x-z by linarith)),sq_nonneg z]
  rw [n,e] at ml
  have sl : (s*a+b)^2 < ((s:ℝ)+1)*(s*a^2+b^2) := by
    linarith only [mul_pos t (sq_pos_of_pos (sub_pos.mpr hi))]
  have r : (m:ℝ)<(s:ℝ)+1 := lt_of_mul_lt_mul_right (ml.trans_lt sl) (by positivity)
  have me : m=s := by have : m<s+1 := by exact_mod_cast r
                      omega
  subst m
  have eq : x=a := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((s:ℝ)*(x+a-z-b))*(x-a)=0 by
      linarith only [e,congrArg (fun u => u*(z+b)) n])).resolve_left
    exact ne_of_gt (mul_pos t (by linarith))
  exact ⟨rfl,eq,by rw [eq] at n;linarith⟩
end

/- AComplete -/
section
theorem flatPair (x z : ℝ) (m : ℕ) :
    es (z::List.replicate m x) 1=m*x+z ∧
    es (z::List.replicate m x) 1 ^ 2 - 2*es (z::List.replicate m x) 2=m*x^2+z^2 := by
  constructor
  · rw [esC,es0,esEq];simp [block]
  rw [pairSq,List.map_cons,List.sum_cons,List.map_replicate,List.sum_replicate,nsmul_eq_mul];ring

theorem fullMin {s k : ℕ} {a b : ℝ} (p : 0<a) (lo : 0<b) (hi : b<a) (ks : k+2≤s)
    (v : List ℝ) (f : Feasible (s*a+b) (ref2 s a b) v) :
    target s a b (k+2) ≤ es v (k+3) := by
  suffices H : ∀ l : ℕ, ∀ t : List ℝ, t.length=l → Feasible (s*a+b) (ref2 s a b) t →
      target s a b (k+2) ≤ es t (k+3) from H _ _ rfl f
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro t len ft
    obtain ⟨w,wl,fw,best,le⟩ := cheapest l (k+3) t len ft
    apply le_trans _ le
    by_cases zero : (0:ℝ)∈w
    · classical
      have u := List.perm_cons_erase zero
      have z (j : ℕ) : es w j=es (w.erase 0) j := (esPerm u j).trans (esZero _ _)
      have m := u.length_eq
      rw [List.length_cons] at m
      rw [z]
      apply ih (w.erase 0).length (by omega) _ rfl
      exact ⟨fun x hx => fw.1 _ (u.mem_iff.mpr (by simp [hx])),
        (z _).symm.trans fw.2.1,(z _).symm.trans fw.2.2⟩
    have pos : ∀ x∈w, 0<x := fun x hx =>
      lt_of_le_of_ne (fw.1 x hx) (by intro eq;rw [←eq] at hx;contradiction)
    have gt : s<w.length := by
      by_contra! h
      have a1 := squares w a
      rw [fw.2.1,fw.2.2] at a1
      unfold ref2 choose2 at a1
      have m := mul_le_mul_of_nonneg_right (show (w.length:ℝ)≤s by exact_mod_cast h) (sq_nonneg a)
      linarith only [a1,m,mul_pos lo (show 0<2*a-b by linarith)]
    obtain ⟨x,z,m,pm,pz,zx⟩ := shape (k:=k) pos (by omega) fw best
    have size := pm.length_eq
    rw [List.length_cons,List.length_replicate] at size
    obtain ⟨n,e⟩ := flatPair x z m
    rw [←esPerm pm,←esPerm pm,fw.2.1,fw.2.2] at e
    rw [←esPerm pm,fw.2.1] at n
    have ee : m*x^2+z^2=s*a^2+b^2 := by rw [←e];unfold ref2 choose2;ring
    obtain ⟨rfl,rfl,rfl⟩ := identify p lo hi (by omega) (by omega) pz zx n.symm ee
    rw [esPerm pm,esC,esEq,esEq,target];exact le_of_eq (by ring)

theorem fullLower (R : Relation) {w : Pop} {s k : ℕ} {a b : ℝ}
    (c : full R w) (ok : OK w) (ks : k+2≤s) (p : 0<a) (lo : 0<b) (hi : b<a)
    (n : mass w=s*a+b) (e : num R w 2=ref2 s a b) :
    target s a b (k+2) ≤ num R w (k+3) := by
  have cmp (t : Pop) (f : full R t) (j : ℕ) : num R t j=es (t.map Prod.snd) j := by
    induction t generalizing j with
    | nil => cases j <;> simp
    | cons x v ih =>
      cases j with
      | zero => simp
      | succ j =>
        rw [num_step,f.1,ih f.2,ih f.2,List.map_cons,esC]
  rw [cmp _ c]
  apply fullMin p lo hi ks
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ok y hy
  · rw [←cmp _ c,num_one,n]
  rw [←cmp _ c,e]
end

/- ALine -/
section
variable (R : Relation)
def along (k s : ℕ) (a : ℝ) (w : Pop) :=
  ∀ b : ℝ, 0≤b → b≤a → mass w=s*a+b → num R w 2=ref2 s a b → target s a b k ≤ num R w (k+1)

theorem pairStep {s k : ℕ} {a : ℝ} (p : 0<a)
    {i j : Nat} {x y : ℝ} {w : Pop} (edge : R.edge i j=false)
    (ok : OK ((i,x)::(j,y)::w))
    (ih : ∀ t : Pop, t.length≤w.length+1 → OK t → along R k s a t) :
    along R k s a ((i,x)::(j,y)::w) := by
  let val := fun (l k : Nat) => num R (near R w (l,0)) k
  have wx := ok (i,x) (by simp)
  have wy := ok (j,y) (by simp)
  have ow := ok_tail (ok_tail ok)
  have small (X Y b : ℝ) (hx : 0≤X) (hy : 0≤Y) (lo : 0≤b) (hi : b≤a)
      (n : X+(Y+mass w)=s*a+b) (e : num R w 2+Y*val j 1+X*val i 1=ref2 s a b)
      (ex : X=0 ∨ Y=0 ∨ b=0 ∨ b=a) :
      target s a b k ≤ num R w (k+1)+Y*val j k+X*val i k := by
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
    rw [show num R w (k+1)+Y*val j k+X*val i k=num R ((i,X)::(j,Y)::w) (k+1) from
      (formula R w edge X Y k).symm]
    exact ends R H p (by rw [mass_cons,mass_cons];exact n)
      (by rw [formula R w edge X Y 1];exact e) z k
  intro b lo hi n e
  rw [mass_cons,mass_cons] at n
  rw [formula R w edge x y 1] at e
  rw [formula R w edge x y k]
  change 0≤x at wx
  change 0≤y at wy
  change x+(y+mass w)=s*a+b at n
  change num R w 2+y*val j 1+x*val i 1=ref2 s a b at e
  change target s a b k ≤ num R w (k+1)+y*val j k+x*val i k
  by_cases bd : x=0 ∨ y=0 ∨ b=0 ∨ b=a
  · exact small x y b wx wy lo hi n e bd
  let d := block s a k
  obtain ⟨u,v,ne,ed,cost⟩ := direction (val i 1-s*a) (val j 1-s*a) (val i k-d) (val j k-d)
  push_neg at bd
  obtain ⟨t,ht,hx,hy,hb,ha,ex⟩ := boundaryHit (lt_of_le_of_ne wx bd.1.symm)
    (lt_of_le_of_ne wy bd.2.1.symm) (lt_of_le_of_ne lo bd.2.2.1.symm)
    (lt_of_le_of_ne hi bd.2.2.2) ne
  have g := small _ _ _ hx hy hb ha (by linarith only [n])
    (by unfold ref2 at e ⊢;linarith only [e,congrArg (fun z => t*z) ed]) ex
  have cut := mul_nonpos_of_nonneg_of_nonpos ht.le cost
  unfold d at cut
  unfold target at g ⊢
  linarith only [g,cut]

theorem core {w : Pop} {s k : ℕ} {a : ℝ} (h : k+2≤s) (p : 0<a) (ok : OK w) :
    along R (k+2) s a w := by
  suffices all : ∀ n : Nat, ∀ t : Pop, t.length≤n → OK t → along R (k+2) s a t from
    all _ w (le_refl _) ok
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t len valid
    rcases separate R t with c|⟨⟨i,x⟩,⟨j,y⟩,v,g,edge⟩
    · intro b l r N E
      rcases l.eq_or_lt with z|l
      · exact ends R valid p N E (.inl z.symm) _
      rcases r.eq_or_lt with z|r
      · exact ends R valid p N E (.inr z) _
      exact fullLower R c valid h p l r N E
    have z := g.length_eq
    simp only [List.length_cons] at z
    have m : mass t=mass ((i,x)::(j,y)::v) := by rw [←num_one R,←num_one R,shuffle R g]
    have vOk : OK ((i,x)::(j,y)::v) := fun q hq => valid q (g.mem_iff.mpr hq)
    unfold along
    rw [m,shuffle R g,shuffle R g]
    exact pairStep R p edge vOk (ih (v.length+1) (by omega))

theorem density {w : Pop} {s k : ℕ} {a b : ℝ} (ok : OK w) (order : 2≤k)
    (pa : 0<a) (lo : 0≤b) (hi : b≤a) (n : mass w=s*a+b) (e : num R w 2=ref2 s a b) :
    (s.choose (k+1):ℝ)*a^(k+1) + s.choose k*a^k*b ≤ num R w (k+1) := by
  by_cases small : s < k
  · rw [Nat.choose_eq_zero_of_lt small,Nat.choose_eq_zero_of_lt (by omega : s<k+1)]
    simpa using num_pos R ok (k+1)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le order
  rw [Nat.add_comm 2 i]
  exact core R (k:=i) (by omega : i+2 ≤ s) pa ok b lo hi n e
end

/- AParam -/
section
theorem parameters {N E : ℝ} (n : 0<N) (e : 0≤E) (g : 2*E<N^2) :
    ∃ (s : ℕ) (a b : ℝ), 1≤s ∧ 0<a ∧ 0≤b ∧ b≤a ∧ N=s*a+b ∧ E=ref2 s a b := by
  let D := N^2-2*E
  have p : 0<D := sub_pos.mpr g
  let s := ⌊N^2/D⌋₊
  have q : 1≤N^2/D := (one_le_div p).mpr (by unfold D;linarith)
  have so : 1≤s := Nat.le_floor (by norm_cast)
  have h : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have j : (0:ℝ)<s+1 := by positivity
  have le : (s:ℝ)*D≤N^2 := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have lt : N^2<((s:ℝ)+1)*D := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  let f := fun a : ℝ => s*a^2+(N-s*a)^2
  have lr : N/((s:ℝ)+1) ≤ N/(s:ℝ) := by
    rw [div_le_div_iff₀ j h];nlinarith
  have L : f (N/((s:ℝ)+1))≤D := by
    calc
      _ = N^2/((s:ℝ)+1) := by unfold f;field_simp;ring
      _ ≤ D := (div_le_iff₀ j).mpr (by linarith)
  have H : D≤f (N/s) := by
    calc
      _ ≤ N^2/(s:ℝ) := (le_div_iff₀ h).mpr (by linarith)
      _ = _ := by unfold f;field_simp;ring
  obtain ⟨a,⟨a1,a2⟩,fa⟩ := intermediate_value_Icc lr
    (show ContinuousOn f _ from (show Continuous f by unfold f;fun_prop).continuousOn)
    (show D∈Set.Icc _ _ from ⟨L,H⟩)
  have ap : 0<a := lt_of_lt_of_le (by positivity : 0<N/((s:ℝ)+1)) a1
  refine ⟨s,a,N-s*a,so,ap,?_,?_,by ring,?_⟩
  · linarith [(le_div_iff₀ h).mp a2]
  · linarith [(div_le_iff₀ j).mp a1]
  unfold f D at fa
  unfold ref2 choose2
  linarith

variable (R : Relation)
theorem massSub {w : Pop} (ok : OK w) (x : Cell) :
    mass (near R w x) ≤ mass w := by
  induction w with
  | nil => exact le_rfl
  | cons y w ih =>
    have h := ih (ok_tail ok)
    have hy := ok y (by simp)
    unfold near at *
    rw [List.filter_cons,mass_cons]
    split
    · rw [mass_cons];linarith
    · linarith

theorem strictMass {w : Pop} (ok : OK w) :
    2*num R w 2 ≤ mass w ^ 2 ∧ (0<mass w → 2*num R w 2 < mass w ^ 2) := by
  induction w with
  | nil => norm_num
  | cons x w ih =>
    have h := ih (ok_tail ok)
    have hx := ok x (by simp)
    have l := mul_le_mul_of_nonneg_left (massSub R (ok_tail ok) x) hx
    rw [num_step R _ _ 1,num_one,mass_cons]
    constructor
    · nlinarith [h.1]
    intro m
    rcases hx.eq_or_lt with z|p
    · rw [←z,zero_add] at m
      simpa [← z] using h.2 m
    · nlinarith [h.1,sq_pos_of_pos p]

theorem allDensities {w : Pop} (ok : OK w) (n : 0<mass w) :
    ∃ (s : ℕ) (a b : ℝ), 1≤s ∧ 0<a ∧ 0≤b ∧ b≤a ∧ mass w=s*a+b ∧
      num R w 2=ref2 s a b ∧ ∀ k : ℕ, 2≤k → target s a b k ≤ num R w (k+1) := by
  obtain ⟨s,a,b,c,p,l,h,N,E⟩ := parameters n (num_pos R ok 2) ((strictMass R ok).2 n)
  exact ⟨s,a,b,c,p,l,h,N,E,fun _ ord => density R ok ord p l h N E⟩
end

/- ASharp -/
section
def different : Relation where
  edge i j := decide (i ≠ j)
  sym i j := by simp [ne_comm]
  irr i := by simp

def labelled : List ℝ → Pop
  | [] => []
  | x::w => (w.length,x)::labelled w

theorem labels {w : List ℝ} {x : Cell} (mem : x∈labelled w) :
    x.1<w.length ∧ x.2∈w := by
  induction w with
  | nil => simp [labelled] at mem
  | cons y w ih =>
    rw [labelled,List.mem_cons] at mem
    rcases mem with rfl|t
    · simp
    · obtain ⟨l,r⟩ := ih t
      exact ⟨by simp;omega,by simp [r]⟩

theorem labelledCount (w : List ℝ) (k : ℕ) :
    num different (labelled w) k=es w k := by
  induction w generalizing k with
  | nil => cases k <;> rfl
  | cons x w ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have g : near different (labelled w) (w.length,x) = labelled w := by
        apply List.filter_eq_self.mpr
        intro z h
        simp [different,(labels h).1.ne']
      rw [labelled,num_step,g,ih,ih,esC]

theorem sharp (s : ℕ) {a b : ℝ} (p : 0≤a) (l : 0≤b) :
    ∃ w : Pop, OK w ∧ mass w=s*a+b ∧ num different w 2=ref2 s a b ∧
      ∀ k : ℕ, num different w (k+1)=target s a b k := by
  refine ⟨labelled (b::List.replicate s a),?_,?_,?_,?_⟩
  · intro x h
    rcases List.mem_cons.mp (labels h).2 with t|t
    · exact t.symm ▸ l
    · rw [(List.mem_replicate.mp t).2];exact p
  · rw [←num_one different,labelledCount];exact (flatPair a b s).1
  · rw [labelledCount]
    obtain ⟨h,t⟩ := flatPair a b s
    rw [h] at t
    unfold ref2 choose2
    linarith
  · intro k
    rw [labelledCount,esC,esEq,esEq,target,mul_comm b]
end

/- AClone -/
section
def liftEdge (R : Relation) : ℕ → ℕ → Bool
  | 0,0 => false
  | 0,j+1 => decide (j%2=0)
  | j+1,0 => decide (j%2=0)
  | i+1,j+1 => R.edge (i/2) (j/2)

def liftGraph (R : Relation) : Relation where
  edge := liftEdge R
  sym i j := by cases i <;> cases j <;> simp [liftEdge,R.sym]
  irr i := by cases i <;> simp [liftEdge,R.irr]

abbrev Family := List (ℕ × ℕ × ℝ)
def evalW (t : Family) (f : ℕ → ℝ) : Pop :=
  t.map fun x => (x.1,x.2.2*f x.2.1)

theorem evalW_cons (i j : ℕ) (a : ℝ) (t : Family) (f : ℕ → ℝ) :
    evalW ((i,j,a)::t) f = (i,a*f j)::evalW t f := rfl

def copies (p : ℕ → ℝ) (both : Bool) : Family → Family
  | [] => []
  | (i,j,a)::t =>
    (2*i+1,j,a*p j)::(if both then (2*i+2,j,a*(1-p j))::copies p both t else copies p both t)

def cut (R : Relation) (i : ℕ) (t : Family) : Family :=
  t.filter fun x => R.edge i x.1

variable (R : Relation) (p f : ℕ → ℝ)
theorem cutEval (i : ℕ) (z : ℝ) (t : Family) :
    near R (evalW t f) (i,z) = evalW (cut R i t) f := by
  simp [near,cut,evalW,List.filter_map,Function.comp_def]

theorem cutCopies (i m : ℕ) (h : m/2=i) (b : Bool) (t : Family) :
    cut (liftGraph R) (m+1) (copies p b t)=copies p b (cut R i t) := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨j,l,a⟩
    have e1 : (liftGraph R).edge (m+1) (2*j+1)=R.edge i j := by
      change R.edge (m/2) (2*j/2)=_
      rw [h,show 2*j/2=j by omega]
    have e2 : (liftGraph R).edge (m+1) (2*j+2)=R.edge i j := by
      change R.edge (m/2) ((2*j+1)/2)=_
      rw [h,show (2*j+1)/2=j by omega]
    unfold cut at *
    cases b <;> cases g : R.edge i j <;> simp [copies,List.filter_cons,e1,e2,g,ih]

theorem seen (z : ℝ) (t : Family) :
    near (liftGraph R) (evalW (copies p true t) f) (0,z)=evalW (copies p false t) f := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨j,l,a⟩
    have e1 : (liftGraph R).edge 0 (2*j+1)=true := by
      change decide (2*j%2=0)=true
      simp
    have e2 : (liftGraph R).edge 0 (2*j+2)=false := by
      change decide ((2*j+1)%2=0)=false
      simp;omega
    unfold near evalW at *
    simp [copies,List.filter_cons,e1,e2,ih]

theorem copyCount (b : Bool) (t : Family) (k : ℕ) :
    num (liftGraph R) (evalW (copies p b t) f) k =
      num R (evalW t (fun j => if b then f j else p j*f j)) k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    induction t with
    | nil => rfl
    | cons x t ht =>
      rcases x with ⟨i,j,a⟩
      have g (m : ℕ) (h : m/2=i) (z : ℝ) :
          num (liftGraph R) (near (liftGraph R) (evalW (copies p b t) f) (m+1,z)) k =
          num R (evalW (cut R i t) (fun j => if b then f j else p j*f j)) k := by
        rw [cutEval,cutCopies R p i m h,ih]
      have e : (liftGraph R).edge (2*i+1) (2*i+2)=false := by
        change R.edge (2*i/2) ((2*i+1)/2)=false
        rw [show 2*i/2=i by omega,show (2*i+1)/2=i by omega,R.irr]
      have drop (x y : ℝ) (w : Pop) :
          near (liftGraph R) ((2*i+2,y)::w) (2*i+1,x)=near (liftGraph R) w (2*i+1,x) := by
        simp [near,List.filter_cons,e]
      have f1 := g (2*i) (by omega)
      have f2 := g (2*i+1) (by omega)
      cases b
      · simp only [copies,Bool.false_eq_true,↓reduceIte,evalW_cons,num_step] at ht f1 ⊢
        rw [ht,f1,cutEval]
        ring
      · simp only [copies,↓reduceIte,evalW_cons,num_step] at ht f1 f2 ⊢
        rw [drop,ht,f1,f2,cutEval]
        ring
end

/- AFractional -/
section
def scale (w : Pop) (p : ℕ → ℝ) : Pop :=
  w.map fun x => (x.1,x.2*p x.1)
def softWalk (P : ℕ → ℕ → ℝ) (F : Pop → ℝ) : Pop → ℝ
  | [] => 0
  | x::w => softWalk P F w + x.2 * F (scale w (P x.1))
def soft (P : ℕ → ℕ → ℝ) (w : Pop) : ℕ → ℝ
  | 0 => 1
  | k+1 => softWalk P (fun v => soft P v k) w
theorem soft_step (P : ℕ → ℕ → ℝ) (x : Cell) (w : Pop) (k : ℕ) :
    soft P (x::w) (k+1)=soft P w (k+1)+x.2*soft P (scale w (P x.1)) k := rfl
theorem scaleScale (w : Pop) (p f : ℕ → ℝ) :
    scale (scale w f) p = scale w (fun j => p j*f j) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold scale at *
    simp [ih,mul_assoc,mul_comm,mul_left_comm]

def Good (t : Family) := ∀ x∈t, 0≤x.2.2
theorem goodCopies {p : ℕ → ℝ} (pr : ∀ i, p i∈Set.Icc (0:ℝ) 1) {t : Family}
    (good : Good t) : Good (copies p true t) := by
  induction t with
  | nil => simp [Good,copies]
  | cons x t ih =>
    rcases x with ⟨i,j,a⟩
    have h : 0≤a := good (i,j,a) (by simp)
    have v := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    intro y hy
    simp only [copies,↓reduceIte,List.mem_cons] at hy
    rcases hy with rfl|rfl|l
    · exact mul_nonneg h (pr j).1
    · exact mul_nonneg h (sub_nonneg.mpr (pr j).2)
    exact v _ l

def Allowed (P : ℕ → ℕ → ℝ) := ∀ i j, P i j ∈ Set.Icc (0:ℝ) 1
variable (P : ℕ → ℕ → ℝ)
theorem representation (pr : Allowed P) {w : Pop} (ok : OK w) :
    ∃ (R : Relation) (t : Family), Good t ∧
      ∀ (f : ℕ → ℝ) (k : ℕ), num R (evalW t f) k=soft P (scale w f) k := by
  induction w with
  | nil =>
    refine ⟨different,[],by simp [Good],?_⟩
    intro f k
    cases k <;> rfl
  | cons x w ih =>
    rcases x with ⟨j,a⟩
    obtain ⟨R,t,g,h⟩ := ih (ok_tail ok)
    refine ⟨liftGraph R,(0,j,a)::copies (P j) true t,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|l
      · exact ok (j,a) (by simp)
      exact goodCopies (pr j) g _ l
    intro f k
    cases k with
    | zero => rfl
    | succ k =>
      change num _ ((0,a*f j)::evalW (copies (P j) true t) f) (k+1)=
        soft P ((j,a*f j)::scale w f) (k+1)
      rw [num_step,soft_step,seen,copyCount,copyCount,scaleScale,h,h]
      rfl

theorem softMass (w : Pop) : soft P w 1=mass w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [soft_step P _ _ 0,mass_cons,ih]
    change mass w+x.2*1=_
    ring

theorem fractionalRepresentation (pr : Allowed P) {w : Pop} (ok : OK w) :
    ∃ (R : Relation) (v : Pop), OK v ∧ mass v=mass w ∧ ∀ k, num R v k=soft P w k := by
  obtain ⟨R,t,g,h⟩ := representation P pr ok
  have one : scale w (fun _ => 1) = w := by simp [scale]
  have c := h (fun _ => 1)
  rw [one] at c
  refine ⟨R,_,?_,?_,c⟩
  · intro y h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    simpa using g x hx
  rw [←num_one R,c,softMass]

theorem densityFractional {w : Pop} {s k : ℕ} {a b : ℝ} (pr : Allowed P) (ok : OK w)
    (order : 2≤k) (pa : 0<a) (lo : 0≤b) (hi : b≤a) (n : mass w=s*a+b)
    (e : soft P w 2=ref2 s a b) :
    (s.choose (k+1):ℝ)*a^(k+1) + s.choose k*a^k*b ≤ soft P w (k+1) := by
  obtain ⟨R,v,g,m,h⟩ := fractionalRepresentation P pr ok
  rw [←h]
  exact density R g order pa lo hi (m.trans n) ((h 2).trans e)

theorem allFractional {w : Pop} (pr : Allowed P) (ok : OK w) (n : 0<mass w) :
    ∃ (s : ℕ) (a b : ℝ), 1≤s ∧ 0<a ∧ 0≤b ∧ b≤a ∧ mass w=s*a+b ∧
      soft P w 2=ref2 s a b ∧ ∀ k : ℕ, 2≤k → target s a b k ≤ soft P w (k+1) := by
  obtain ⟨R,v,g,m,h⟩ := fractionalRepresentation P pr ok
  obtain ⟨s,a,b,c,p,l,u,N,E,H⟩ := allDensities R g (m.symm ▸ n)
  exact ⟨s,a,b,c,p,l,u,m.symm.trans N,(h 2).symm.trans E,fun k t => (H k t).trans_eq (h _)⟩
end

/- AZeta -/
section
def u (j : ℕ) : ℝ := 1/((j:ℝ)+1)
open Filter Topology
def Z (m : ℕ) := (riemannZeta (m:ℂ)).re
theorem zSeries {m : ℕ} (hm : 1 < m) :
    HasSum (fun j => (u j)^m) (Z m) := by
  have sm := (Real.summable_one_div_nat_pow.mpr hm)
  have ss := (summable_nat_add_iff 1).mpr sm
  have t : Summable (fun j => (u j)^m) := by
    simpa [u,div_pow] using ss
  have eq : riemannZeta (m:ℂ)= ((∑' j, (u j)^m : ℝ):ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using (show (1:ℝ)<m by exact_mod_cast hm)),
      Complex.ofReal_tsum]
    apply tsum_congr; intro j
    simp [u,Complex.cpow_natCast,div_pow]
  unfold Z;rw [eq,Complex.ofReal_re];exact t.hasSum

def prodP : ℕ → ℝ → ℝ
  | 0,_ => 1
  | k+1,x => prodP k x*(1-((k:ℝ)+1)*x)
def expandZ (F : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,m => F m
  | k+1,m => expandZ F k m - ((k:ℝ)+1)*expandZ F k (m+1)

theorem productForm (k : ℕ) (x : ℝ) :
    prodP k x = ∏ j ∈ Finset.range k, (1-((j:ℝ)+1)*x) := by
  induction k with
  | zero => simp [prodP]
  | succ k ih => rw [prodP,Finset.prod_range_succ,ih]

theorem zetaProduct (k m : ℕ) (hm : 1<m) :
    HasSum (fun j => (u j)^m*prodP k (u j)) (expandZ Z k m) := by
  induction k generalizing m with
  | zero => simpa [prodP,expandZ] using zSeries hm
  | succ k ih =>
    rw [expandZ]
    convert (ih m hm).sub ((ih (m+1) (by omega)).mul_left ((k:ℝ)+1)) using 1
    funext j
    rw [prodP,pow_succ]
    ring

def volumeZ (k : ℕ) : ℝ := (k:ℝ)/((k+4).factorial:ℝ)*(1+((k:ℝ)+1)*expandZ Z k 2)
theorem volumeSeries (k : ℕ) :
    volumeZ k = (k:ℝ)/((k+4).factorial:ℝ)*
       (1+((k:ℝ)+1)*∑' j, (u j)^2*(∏ i ∈ Finset.range k, (1-((i:ℝ)+1)*u j))) := by
  simp_rw [←productForm]
  rw [(zetaProduct k 2 (by decide)).tsum_eq,volumeZ]

theorem volume3 : volumeZ 1=(1+2*(Z 2-Z 3))/120 := by
  norm_num [volumeZ,expandZ,Nat.factorial];ring
theorem volume4 : volumeZ 2=(1+3*(Z 2-3*Z 3+2*Z 4))/360 := by
  norm_num [volumeZ,expandZ,Nat.factorial];ring
theorem volume5 : volumeZ 3=(1+4*(Z 2-6*Z 3+11*Z 4-6*Z 5))/1680 := by
  norm_num [volumeZ,expandZ,Nat.factorial];ring
theorem volume6 : volumeZ 4=(1+5*(Z 2-10*Z 3+35*Z 4-50*Z 5+24*Z 6))/10080 := by
  norm_num [volumeZ,expandZ,Nat.factorial];ring
end

/- ACoeff -/
section
def coeff : ℕ → ℕ → ℤ
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | k+1,i+1 => coeff k (i+1)-((k:ℤ)+1)*coeff k i

theorem coeffZero (k : ℕ) : coeff k 0=1 := by cases k <;> rfl
theorem coeffOut {k i : ℕ} (h : k < i) : coeff k i=0 := by
  induction k generalizing i with
  | zero => cases i with
    | zero => omega
    | succ i => rfl
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i => rw [coeff,ih (by omega),ih (by omega)];ring

theorem expandFinite (F : ℕ → ℝ) (k m : ℕ) :
    expandZ F k m=∑ i ∈ Finset.range (k+1), (coeff k i:ℝ)*F (m+i) := by
  induction k generalizing m with
  | zero => simp [coeff,expandZ]
  | succ k ih =>
    rw [expandZ,ih,ih]
    conv_lhs =>
      lhs
      rw [←show (∑ i ∈ Finset.range (k+1+1), (coeff k i:ℝ)*F (m+i)) =
              ∑ i ∈ Finset.range (k+1), (coeff k i:ℝ)*F (m+i) by
           rw [Finset.sum_range_succ,coeffOut (by omega : k<k+1)];simp]
      rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [coeffZero,Nat.add_zero,Int.cast_one,one_mul]
    simp only [coeff,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_one]
    simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
    simp only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
    ring

theorem polynomialCoeff (k : ℕ) (x : ℝ) :
    prodP k x=∑ i ∈ Finset.range (k+1), (coeff k i:ℝ)*x^i := by
  have g (t m : ℕ) : expandZ (fun j => x^j) t m=prodP t x*x^m := by
    induction t generalizing m with
    | zero => simp [expandZ,prodP]
    | succ t ih => rw [expandZ,ih,ih,prodP];ring
  simpa using (g k 0).symm.trans (expandFinite _ k 0)

theorem volumeFinite (k : ℕ) :
    volumeZ k=(k:ℝ)/((k+4).factorial:ℝ)*
       (1+((k:ℝ)+1)*(∑ i ∈ Finset.range (k+1), (coeff k i:ℝ)*(riemannZeta ((↑(2+i:ℕ)):ℂ)).re)) := by
  rw [volumeZ,expandFinite]
  rfl
end

/- AIntegral -/
section
def den (k : ℕ) : ℝ := ((k:ℝ)+3)*(k+4)
def integrand (k : ℕ) (l x : ℝ) :=
  x^(k+1)*((k+2:ℝ)-(k+1:ℝ)*l*x)*(l*x-1)
def antider (k : ℕ) (l x : ℝ) :=
  -(x^(k+2))+((2*(k:ℝ)+3)*l/((k:ℝ)+3))*x^(k+3)-
    (((k:ℝ)+1)*l^2/((k:ℝ)+4))*x^(k+4)

theorem antiOK (k : ℕ) (l x : ℝ) :
    HasDerivAt (antider k l) (integrand k l x) x := by
  have a := (hasDerivAt_pow (k+2) x).neg
  have b := (hasDerivAt_pow (k+3) x).const_mul ((2*(k:ℝ)+3)*l/((k:ℝ)+3))
  have c := (hasDerivAt_pow (k+4) x).const_mul (((k:ℝ)+1)*l^2/((k:ℝ)+4))
  convert (a.add b).sub c using 1
  unfold integrand
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring

theorem integralOK (k : ℕ) (l : ℝ) :
    ∫ x in (1/l)..1, integrand k l x = antider k l 1-antider k l (1/l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => antiOK k l x)
  exact (show Continuous (integrand k l) by unfold integrand;fun_prop).intervalIntegrable _ _

theorem antiLeft (k : ℕ) {l : ℝ} (p : 0<l) :
    antider k l (1/l) = -3*(1/l)^(k+2)/den k := by
  unfold antider den
  rw [show (1/l)^(k+4)=(1/l)^(k+2)*(1/l)^2 by ring,
      show (1/l)^(k+3)=(1/l)^(k+2)*(1/l) by ring]
  generalize (1/l)^(k+2)=z
  field_simp
  ring

theorem antiRight (k : ℕ) (x : ℝ) :
    antider k (1+x) 1 =
    (-3*(1-x)*(1-((k:ℝ)+1)*x)-((k:ℝ)+1)*k*x^2)/den k := by
  simp only [antider,den,one_pow]
  field_simp
  ring
end

/- ATelescope -/
section
open Filter Topology
def W (k j : ℕ) := (1-u j)*prodP (k+1) (u j)
def piece (k j : ℕ) : ℝ :=
  2*prodP k (u j)*(∫ x in (1/(1+u j))..1, integrand k (1+u j) x)

theorem shiftP (k : ℕ) {x : ℝ} (p : 0<1+x) :
    prodP (k+1) (x/(1+x))=prodP k x*(1/(1+x))^(k+1) := by
  induction k with
  | zero => simp [prodP];field_simp
  | succ k ih =>
    rw [prodP,ih,prodP,pow_succ _ (k+1)]
    push_cast
    generalize (1/(1+x))^(k+1)=v
    field_simp
    ring

theorem Wnext (k j : ℕ) :
    W k (j+1) = prodP k (u j)*(1/(1+u j))^(k+2) := by
  have p : 0<1+u j := by unfold u;positivity
  have e : u (j+1)=u j/(1+u j) := by unfold u;push_cast;field_simp
  rw [W,e,shiftP k p,pow_succ _ (k+1)]
  generalize (1/(1+u j))^(k+1)=v
  field_simp

theorem pieceEq (k j : ℕ) :
    piece k j=2/den k*(3*(W k (j+1)-W k j)-((k:ℝ)+1)*k*((u j)^2*prodP k (u j))) := by
  rw [piece,integralOK,antiLeft k (by unfold u;positivity),antiRight,Wnext,W,prodP]
  ring

theorem Wlimit (k : ℕ) : Tendsto (W k) atTop (𝓝 1) := by
  have u0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h (m : ℕ) : Tendsto (fun j => prodP m (u j)) atTop (𝓝 1) := by
    induction m with
    | zero => exact tendsto_const_nhds
    | succ m ih =>
      simpa [prodP] using ih.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub (u0.const_mul ((m:ℝ)+1)))
  simpa [W] using ((tendsto_const_nhds (x:=(1:ℝ))).sub u0).mul (h (k+1))

theorem piecesLimit (k : ℕ) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, piece k j) atTop
      (𝓝 (2/den k*(3-((k:ℝ)+1)*k*expandZ Z k 2))) := by
  have z : W k 0 = 0 := by simp [W,u]
  simp_rw [pieceEq,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_range_sub,z,sub_zero]
  simpa using (((Wlimit k).const_mul 3).sub
    ((zetaProduct k 2 (by decide)).tendsto_sum_nat.const_mul (((k:ℝ)+1)*k))).const_mul (2/den k)

theorem areaAlgebra (k : ℕ) :
    (2/((k:ℝ)+4)-2/den k*(3-((k:ℝ)+1)*k*expandZ Z k 2))/
      (2*((k+2).factorial:ℝ))=volumeZ k := by
  unfold volumeZ den
  rw [Nat.factorial_succ (k+3),Nat.factorial_succ (k+2)]
  push_cast
  have p : (0:ℝ)<(k+2).factorial := by positivity
  field_simp
  ring

theorem areaLimit (k : ℕ) :
    Tendsto (fun n => (2/((k:ℝ)+4)-∑ j ∈ Finset.range n, piece k j)/
      (2*((k+2).factorial:ℝ))) atTop (𝓝 (volumeZ k)) := by
  rw [←areaAlgebra]
  exact ((tendsto_const_nhds.sub (piecesLimit k)).div_const _)
end

/- ABridge -/
section
theorem bcAll (s k : ℕ) (a : ℝ) :
    ((k:ℝ)+1)*block s a (k+1)=((s:ℝ)-k)*a*block s a k := by
  rcases le_or_gt k s with le|lt
  · exact bc a le
  simp [block,Nat.choose_eq_zero_of_lt lt,Nat.choose_eq_zero_of_lt (by omega : s<k+1)]

theorem sUnit (j : ℕ) : ((j+1:ℕ):ℝ)*u j=1 := by
  unfold u
  push_cast
  field_simp

theorem normalizedBlock (k j : ℕ) (x : ℝ) :
    ((k+1).factorial:ℝ)*block (j+1) (u j*x) (k+1)=prodP k (u j)*x^(k+1) := by
  induction k with
  | zero =>
    simp [block,prodP,←mul_assoc,sUnit]
    rw [←Nat.cast_add_one,sUnit,one_mul]
  | succ k ih =>
    rw [Nat.factorial_succ (k+1),Nat.cast_mul,Nat.cast_succ,mul_comm _ (((k+1).factorial:ℝ)),
      mul_assoc,bcAll,←mul_assoc,mul_comm (((k+1).factorial:ℝ)) _,mul_assoc,ih,prodP,pow_succ _ (k+1)]
    have t : (((j+1:ℕ):ℝ)-((k+1:ℕ):ℝ))*(u j*x)=(1-((k:ℝ)+1)*u j)*x := by
      rw [←mul_assoc,sub_mul,sUnit,Nat.cast_succ]
    rw [t]
    ring

def curve (k j : ℕ) (x : ℝ) :=
  ((k+2).factorial:ℝ)*target (j+1) (u j*x) (1-x) (k+1)
def abscissa (j : ℕ) (x : ℝ) := 2*ref2 (j+1:ℕ) (u j*x) (1-x)

theorem normalizedCurve (k j : ℕ) (x : ℝ) :
    curve k j x=prodP k (u j)*x^(k+1)*((k+2:ℝ)-(k+1:ℝ)*(1+u j)*x) := by
  unfold curve target
  rw [mul_add,normalizedBlock (k+1),←mul_assoc,Nat.factorial_succ (k+1),Nat.cast_mul,
    mul_assoc (((k+1+1:ℕ):ℝ)) _ _,normalizedBlock,prodP,pow_succ _ (k+1)]
  push_cast
  ring

theorem abscissaEq (j : ℕ) (x : ℝ) : abscissa j x=2*x-(1+u j)*x^2 := by
  have t := sUnit j
  unfold abscissa ref2 choose2
  linear_combination ((j+1:ℕ)*u j*x^2-u j*x^2+2*x-x^2)*t

theorem abscissaDeriv (j : ℕ) (x : ℝ) :
    HasDerivAt (abscissa j) (-2*((1+u j)*x-1)) x := by
  have e : abscissa j=fun y => 2*y-(1+u j)*y^2 := funext (abscissaEq j)
  rw [e]
  convert ((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul (1+u j)) using 1
  norm_num
  ring
end

/- AArea -/
section
open Filter Topology
def strip (j : ℕ) := Set.Icc (1/(1+u j)) 1

theorem onStrip {j : ℕ} {x : ℝ} (h : x∈strip j) :
    0<u j*x ∧ 0≤1-x ∧ 1-x≤u j*x ∧ 1=((j+1:ℕ):ℝ)*(u j*x)+(1-x) := by
  have p : 0<u j := by unfold u;positivity
  have a : 0<x := lt_of_lt_of_le (by positivity : 0<1/(1+u j)) h.1
  refine ⟨by positivity,sub_nonneg.mpr h.2,?_,?_⟩
  · linarith [(div_le_iff₀ (by positivity : 0<1+u j)).mp h.1]
  · rw [←mul_assoc,sUnit];ring

theorem curveBound (P : ℕ → ℕ → ℝ) {j k : ℕ} {x : ℝ} {w : Pop} (hk : 1≤k)
    (pr : Allowed P) (ok : OK w) (n : mass w=1) (h : x∈strip j)
    (e : 2*soft P w 2=abscissa j x) :
    curve k j x ≤ ((k+2).factorial:ℝ)*soft P w (k+2) := by
  obtain ⟨p,l,r,N⟩ := onStrip h
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ)≤(k+2).factorial)
  exact densityFractional P pr ok (by omega : 2≤k+1) p l r (n.trans N) (by unfold abscissa at e;linarith)

theorem curveSharp {j : ℕ} {x : ℝ} (h : x∈strip j) :
    ∃ w : Pop, OK w ∧ mass w=1 ∧ 2*num different w 2=abscissa j x ∧
      ∀ k : ℕ, ((k+2).factorial:ℝ)*num different w (k+2)=curve k j x := by
  obtain ⟨p,l,_,N⟩ := onStrip h
  obtain ⟨w,g,m,e,hits⟩ := sharp (j+1) p.le l
  exact ⟨w,g,m.trans N.symm,by rw [e];rfl,fun k => by rw [hits];rfl⟩

def lowerArea (k j : ℕ) :=
  ∫ x in (1/(1+u j))..1, curve k j x * (-deriv (abscissa j) x)
def upperArea (k : ℕ) := ∫ x in (0:ℝ)..1, x^(k+2) * (2*x)

theorem lowerPiece (k j : ℕ) : lowerArea k j=piece k j := by
  unfold lowerArea piece
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [(abscissaDeriv j x).deriv,normalizedCurve,integrand]
  ring

theorem upperPiece (k : ℕ) : upperArea k=2/((k:ℝ)+4) := by
  let f := fun x : ℝ => (2/((k:ℝ)+4))*x^(k+4)
  have h (x : ℝ) : HasDerivAt f (x^(k+2)*(2*x)) x := by
    convert (hasDerivAt_pow (k+4) x).const_mul (2/((k:ℝ)+4)) using 1
    push_cast
    field_simp
    ring
  unfold upperArea
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((show Continuous (fun x : ℝ => x^(k+2)*(2*x)) by fun_prop).intervalIntegrable _ _)]
  simp [f]

theorem volumeFromCurves (k : ℕ) :
    Tendsto (fun n => (upperArea k-∑ j ∈ Finset.range n, lowerArea k j)/
      (2*((k+2).factorial:ℝ))) atTop (𝓝 (volumeZ k)) := by
  simp_rw [upperPiece,lowerPiece]
  exact areaLimit k
end

/- ACover -/
section
theorem stripEndpoints (j : ℕ) :
    abscissa j 1=1-u j ∧ abscissa j (1/(1+u j))=1-u (j+1) := by
  constructor
  · rw [abscissaEq];ring
  · rw [abscissaEq]
    unfold u
    push_cast
    field_simp
    ring

theorem stripStrict (j : ℕ) : StrictAntiOn (abscissa j) (strip j) := by
  intro x hx y _ h
  have p : 0<1+u j := by unfold u;positivity
  have g : 1≤x*(1+u j) := (div_le_iff₀ p).mp hx.1
  have t : 0<(x+y)*(1+u j)-2 := by nlinarith [mul_lt_mul_of_pos_right h p]
  rw [abscissaEq,abscissaEq]
  nlinarith only [mul_pos (sub_pos.mpr h) t]

theorem stripCover {q : ℝ} (l : 0≤q) (h : q<1) :
    ∃ (j : ℕ) (x : ℝ), x∈strip j ∧ abscissa j x=q := by
  obtain ⟨s,a,b,c,p,v,t,n,e⟩ :=
    parameters (N:=1) (E:=q/2) (by norm_num) (by linarith) (by linarith)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le c
  rw [Nat.add_comm 1 j] at n e
  have ax : u j*(1-b)=a := by
    rw [show 1-b=((j+1:ℕ):ℝ)*a by linarith,←mul_assoc,mul_comm (u j),sUnit,one_mul]
  refine ⟨j,1-b,⟨?_,by linarith⟩,?_⟩
  · apply (div_le_iff₀ (by unfold u;positivity)).mpr
    nlinarith
  · rw [abscissa,ax,sub_sub_cancel]
    linarith

theorem sharpAtDensity {q : ℝ} (l : 0≤q) (h : q<1) :
    ∃ (j : ℕ) (x : ℝ) (v : Pop), x∈strip j ∧ abscissa j x=q ∧
      OK v ∧ mass v=1 ∧ 2*num different v 2=q ∧
      ∀ (k : ℕ), 1≤k →
        ((k+2).factorial:ℝ)*num different v (k+2)=curve k j x ∧
        ∀ (P : ℕ → ℕ → ℝ) (w : Pop), Allowed P → OK w → mass w=1 →
          2*soft P w 2=q → num different v (k+2) ≤ soft P w (k+2) := by
  obtain ⟨j,x,s,rfl⟩ := stripCover l h
  obtain ⟨v,g,n,e,eq⟩ := curveSharp s
  refine ⟨j,x,v,s,rfl,g,n,e,?_⟩
  intro k hk
  refine ⟨eq k,?_⟩
  intro P w pr ok m f
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(k+2).factorial by positivity)
  rw [eq]
  exact curveBound P hk pr ok m s f
end

#print axioms linearMM
#print axioms improve
#print axioms pairStep
#print axioms density
#print axioms allDensities
#print axioms sharp
#print axioms fractionalRepresentation
#print axioms densityFractional
#print axioms allFractional
#print axioms stripStrict
#print axioms stripEndpoints
#print axioms sharpAtDensity
#print axioms zetaProduct
#print axioms volumeSeries
#print axioms polynomialCoeff
#print axioms volumeFinite
#print axioms normalizedCurve
#print axioms volumeFromCurves
#print axioms volume3
#print axioms volume4
#print axioms volume5
#print axioms volume6
end GP.Affine
end
