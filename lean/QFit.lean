import QMove
import QCost
import QBalance

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


theorem compareReal (k : Bool) {n r s m l V : ℝ} (hn : 1≤n) (hs : 1≤s)
    (hr : 0≤r) (rn : r≤n) (lv : 0≤V) (hv : V≤s)
    (x y z : Pt n) (eq : z.i=y.i) (le : y.t≤z.t) (one : z.t≤y.t+1)
    (ed : z.e=y.e-r) (ex : z.e=x.e+V/2)
    (gm : |y.val k-m| ≤ 64*pw k n*s)
    (sl : |slope k y.i y.t-l| *r ≤ 100*pw k n) :
    |x.val k-(m-r*l)| ≤ 200*pw k n*s := by
  have p : 0≤pw k n := by cases k <;> simp [pw] <;> nlinarith
  have t := Pt.compare k x z (by linarith) (by linarith)
  have f := abs_le.mp (moveCost k hn y z eq le one hr rn ed)
  have h := abs_le.mp gm
  have eqr : |(slope k y.i y.t-l)*r| = |slope k y.i y.t-l| *r := by rw [abs_mul,abs_of_nonneg hr]
  rw [←eqr] at sl
  have w := abs_le.mp sl
  have u1 : pw k n≤pw k n*s := by nlinarith
  have u2 := mul_le_mul_of_nonneg_left hv p
  have lip := t.lip
  rw [ex] at lip
  exact abs_le.mpr ⟨by linarith only [lip,w.2,h.1,f.1,u1,u2,p],
    by linarith only [t.mono,w.1,h.2,f.2,u1,p]⟩

theorem pointFit {n i E a b r : ℕ} {v : Word} (p : Point n i E a b v r) (pa : 1≤a)
    (x : Pt (n:ℝ)) (ee : x.e=E) :
    ((i:ℝ)+1)*((n:ℝ)^2-2*E) ≤ 2*(n:ℝ)^2 ∧
    |x.val false-6*((elem (a::b::v) 3:ℝ)-r*(elem v 1:ℝ))| ≤ 200*n*((i:ℝ)+1) ∧
    |x.val true-24*((elem (a::b::v) 4:ℝ)-r*(elem v 2:ℝ))| ≤ 200*(n:ℝ)^2*((i:ℝ)+1) := by
  obtain ⟨w,l,h,sz,D⟩ := dataOf p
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
    rw [ee,ed,Pt.e,yi,yt];unfold V s;linarith only [D.edges]
  have u1 := threeCost hn sp la ha l h vl vh
  have u2 := fourCost hn sp sn bp bn la ha l h vl vh
  have ei := zi.trans yi.symm
  refine ⟨?_,?_,?_⟩
  · have lo := (Pt.within true (Pt.left pos i) z pos zi.symm z.h).order
    change edge n i n≤z.e at lo
    rw [firstE,ex,ee,start,u] at lo
    have q := mul_le_mul_of_nonneg_left lo (show 0≤(i:ℝ)+1 by positivity)
    have id : ((i:ℝ)+1)*((1-1/((i:ℝ)+1))*(n:ℝ)^2/2)=i*(n:ℝ)^2/2 := by field_simp;ring
    rw [id] at q
    unfold s at *
    linarith only [q,mul_le_mul sn vh vl (by positivity),show (n:ℝ)*((i:ℝ)+1)≤(n:ℝ)^2 by nlinarith only [sn,pos]]
  · have t := compareReal false (m:=6*(elem (a::b::v) 3:ℝ)) (l:=6*(elem v 1:ℝ))
      hn sp rp rn vl vh x y z ei le one ed ex
    rw [show 6*((elem (a::b::v) 3:ℝ)-r*(elem v 1:ℝ))=6*(elem (a::b::v) 3:ℝ)-r*(6*(elem v 1:ℝ)) by ring]
    apply t
    · rw [Pt.val,yi,yt,D.tri]
      change _ ≤ 64*(n:ℝ)*s
      exact u1.1.trans (by nlinarith [show 0≤(n:ℝ)*s by positivity])
    rw [yi,yt,D.first];change _ ≤ 100*(n:ℝ)
    linarith only [rn,rp,mul_le_mul_of_nonneg_right u1.2 rp]
  have t := compareReal true (m:=24*(elem (a::b::v) 4:ℝ)) (l:=24*(elem v 2:ℝ))
    hn sp rp rn vl vh x y z ei le one ed ex
  rw [show 24*((elem (a::b::v) 4:ℝ)-r*(elem v 2:ℝ))=24*(elem (a::b::v) 4:ℝ)-r*(24*(elem v 2:ℝ)) by ring]
  apply t
  · rw [Pt.val,yi,yt,D.quad];exact u2.1
  rw [yi,yt,D.second];change _ ≤ 100*(n:ℝ)^2
  exact (mul_le_mul u2.2 rn rp (by positivity)).trans (by ring_nf;exact le_rfl)

end GP.Q
