import DRound
import DSpot
import QBalance
import DRoof

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


def errC (k : ℕ) := 2*((k+2)*(k+1))*k+(k+2)*(k+1)
theorem errEq (k : ℕ) : (errC k:ℝ)=2*K k*k+K k := by unfold errC K;push_cast;ring
theorem slopeCost (p i a : ℕ) {n t : ℝ} (hn : 1≤n) (l : ((i:ℝ)+1)*a≤t)
    (h : t≤((i:ℝ)+1)*a+2*((i:ℝ)+1)) (q : t≤n) :
    slope (p+1) i t-fact (p+1)*Affine.block i a (p+1) ≤
      K (p+1)*((p:ℝ)+1)*n^p*(2*((i:ℝ)+1)) := by
  rw [←slopeAt]
  have z := Kp (p+1)
  have nn : 0≤n := by linarith
  obtain ⟨ap,ab⟩ := ampRange (p+1) i
  have g := powGap p (by positivity) l q
  have m := mul_le_mul_of_nonneg_left (show t-((i:ℝ)+1)*a ≤ 2*((i:ℝ)+1) by linarith)
      (show 0≤((p:ℝ)+1)*n^p by positivity)
  have r := mul_le_mul_of_nonneg_left (g.trans m) (mul_nonneg ap z.le)
  have b := mul_le_mul_of_nonneg_right ab
    (show 0≤K (p+1)*((p:ℝ)+1)*n^p*(2*((i:ℝ)+1)) by positivity)
  unfold slope
  linarith only [r,b]

theorem pointFit (j : ℕ) {n i E a b r : ℕ} {v : Word} (p : Point n i E a b v r) (pa : 1≤a)
    (x : Pt (n:ℝ)) (ee : x.e=E) :
    ((i:ℝ)+1)*((n:ℝ)^2-2*E) ≤ 2*(n:ℝ)^2 ∧
    fact (j+1)*((elem (a::b::v) (j+3):ℝ)-r*(elem v (j+1):ℝ)) ≤
      x.val (j+1)+errC (j+1)*(n:ℝ)^(j+1)*((i:ℝ)+1) := by
  obtain ⟨w,l,h,sz,D⟩ := GP.Q.dataOf p
  let s := (i:ℝ)+1
  let V := s*w*(1-w)
  have sp : 1≤s := by unfold s; simp
  have ap : 1≤(a:ℝ) := by exact_mod_cast pa
  have sn : s≤n := by change (n:ℝ)=s*(a+w)+b at sz;nlinarith [(Nat.cast_nonneg (α:=ℝ) b)]
  have hn := sp.trans sn
  have pos : (0:ℝ)<n := by linarith
  have bp := Nat.cast_nonneg (α:=ℝ) b
  have rp := Nat.cast_nonneg (α:=ℝ) r
  have bn : (b:ℝ)≤n := by exact_mod_cast (show b≤n by have := p.stage.sz;omega)
  have rn : (r:ℝ)≤n := by exact_mod_cast (show r≤n by have := p.stage.sz;have := p.reserve;omega)
  have av : ((n:ℝ)-b)*u i=a+w := by rw [sz,add_sub_cancel_right,u];field_simp
  have rs : (b:ℝ)+r≤((n:ℝ)-b)*u i := by
    rw [av];linarith [show (b:ℝ)+r≤a by exact_mod_cast p.reserve]
  have la := bp.trans ((le_add_of_nonneg_right rp).trans rs)
  have ha : ((n:ℝ)-b)*u i ≤ n := by nlinarith only [bp,mul_le_mul_of_nonneg_left (uq i) (sub_nonneg.mpr bn)]
  have vl : 0≤V := mul_nonneg (by nlinarith only [sp,l] : 0≤s*w) (by linarith)
  have vh : V≤s := by unfold V;have sw := mul_nonneg (show 0≤s by linarith only [sp]) l; nlinarith only [sw,l,h,sp,mul_nonneg sw l,mul_le_mul_of_nonneg_left h (show 0≤s by linarith only [sp])]
  obtain ⟨y,z,yi,yt,zi,le,one,ed⟩ := smallMove pos bp rp rs
    (by rcases Nat.eq_zero_or_pos b with e|e;left;exact_mod_cast e;right;exact_mod_cast e)
    (by intro eq;exact_mod_cast p.zero (by exact_mod_cast eq))
  have ex : z.e=x.e+V/2 := by
    rw [ee,ed,Pt.e,yi,yt]
    have he : (E:ℝ)+r=edge n i ((n:ℝ)-b)-V/2 := D.edges
    linarith only [he]

  have ei := zi.trans yi.symm
  refine ⟨?_,?_⟩
  · have lo := (Pt.within (j+1) (Pt.left pos i) z pos zi.symm z.h).order
    change edge n i n≤z.e at lo
    rw [firstE,ex,ee,start,u] at lo
    have q := mul_le_mul_of_nonneg_left lo (show 0≤(i:ℝ)+1 by positivity)
    have id : ((i:ℝ)+1)*((1-1/((i:ℝ)+1))*(n:ℝ)^2/2)=i*(n:ℝ)^2/2 := by field_simp;ring
    rw [id] at q
    unfold s at *
    linarith only [q,mul_le_mul sn vh vl (by positivity),show (n:ℝ)*((i:ℝ)+1)≤(n:ℝ)^2 by nlinarith only [sn,pos]]

  have v0 := minBlock v (j+1) a (fun x hx => (p.stage.bal x hx).1)
  rw [p.stage.len] at v0
  have z0 := z.h
  have y0 := y.l
  rw [yi,yt] at y0
  have g0 := stepG (j+1) pos y0 (by rw [←yt];exact le : (n:ℝ)-b ≤ z.t)
  have bz : edge n i ((n:ℝ)-b)-edge n i z.t=r := by
    unfold Pt.e at ed
    rw [yi,yt,zi] at ed
    linarith
  rw [bz] at g0
  have ca := slopeCost j i a hn (t:=z.t)
    (by rw [yt] at le;linarith [mul_nonneg (by positivity : 0≤(i:ℝ)+1) l])
    (by rw [yt] at one;linarith [mul_le_mul_of_nonneg_left h (by positivity : 0≤(i:ℝ)+1),
       Nat.cast_nonneg (α:=ℝ) i]) z0
  have kp := Kp (j+1)
  have fl := fp (j+1)
  have vv := mul_le_mul_of_nonneg_left v0 fl.le
  have b1 := mul_le_mul_of_nonneg_right ca rp
  have b2 := mul_le_mul_of_nonneg_right vv rp
  have b3 := mul_le_mul_of_nonneg_left rn
    (show 0≤K (j+1)*((j:ℝ)+1)*(n:ℝ)^j*(2*((i:ℝ)+1)) by positivity)
  have b4 := mul_le_mul_of_nonneg_left (flatMajor p.stage.sz p.stage.len sz (j+1)) fl.le
  have fit : fact (j+1)*(elem (a::b::v) (j+3):ℝ) ≤ g (j+1) n i ((n:ℝ)-b) := by
    rw [gRef,av,sub_sub_cancel];exact b4
  have lip := (Pt.compare (j+1) x z pos (by linarith)).lip
  rw [ex,Pt.val,zi] at lip
  have b5 := mul_le_mul_of_nonneg_left ((half_le_self vl).trans vh)
    (show 0≤K (j+1)*(n:ℝ)^(j+1) by positivity)
  unfold pw at lip
  unfold s at b5
  rw [errEq,Nat.cast_succ,pow_succ (n:ℝ) j]
  rw [pow_succ (n:ℝ) j] at lip b5
  linarith only [g0.2,fit,lip,b1,b2,b3,b5]
end GP.All
