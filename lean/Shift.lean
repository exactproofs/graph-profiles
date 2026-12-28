import Ray
namespace GP.Tri
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


def Bound (n e q : Int) := ∀ d b k f : Int, 0<d → 0≤b → b≤d →
  -f ≤ debt n e d b k → debt n e d b k ≤ f → 0≤gap n e q d b f

def Easy (n e q : Int) := ∀ d : Int, 0≤energy n e q d

theorem onBorder {n e q d b f : Int} (base : Easy n e q) (pos : 0<d)
    (fp : 0≤f) (edge : b=0 ∨ b=d) : 0≤gap n e q d b f := by
  have g := base d
  have h := Int.mul_nonneg (show 0≤d by omega) fp
  rcases edge with rfl|rfl <;> simp [gap] <;> omega

theorem move {n e q d b f k x y u v s r : Int}
    (xp : 0<x) (yp : 0<y) (bp : 0<b) (dp : b<d)
    (ok : -f ≤ debt n e d b k) (ok' : debt n e d b k ≤ f)
    (close : ∀ m X Y : Int, 0<m → 0≤X → 0≤Y →
        let N := m*n+(X-m*x)+(Y-m*y)
        let E := m*m*e+m*(u*(X-m*x)+v*(Y-m*y))
        let Q := m*m*m*q+m*m*(s*(X-m*x)+r*(Y-m*y))
        Easy N E Q ∧ (X=0 ∨ Y=0 → Bound N E Q)) :
    0≤gap n e q d b f := by
  let a := n*b-e-b*b
  obtain ⟨h,j,ne,ed,cost⟩ := orient (u-(n-b)) (v-(n-b)) (s+a) (r+a)
  obtain ⟨m,t,hm,ht,hx,hy,lo,hi,edge⟩ := exitRay xp yp bp dp ne
  have g := close m _ _ hm hx hy
  let V := t*(h+j)
  let Z := m*m*t*(s*h+r*j)
  have he : u*h+v*j=(n-b)*(h+j) := by
    rw [Int.sub_mul u (n-b),Int.sub_mul v (n-b)] at ed
    rw [Int.mul_add (n-b)]
    omega
  have en : m*n+(m*x+t*h-m*x)+(m*y+t*j-m*y) = m*n+V := by unfold V;ipoly
  have ee : m*m*e+m*(u*(m*x+t*h-m*x)+v*(m*y+t*j-m*y)) =
      m*m*e+(m*n-m*b)*V := by
    rw [show u*(m*x+t*h-m*x)+v*(m*y+t*j-m*y)=t*(u*h+v*j) by ipoly,he]
    unfold V;ipoly
  have eq : m*m*m*q+m*m*(s*(m*x+t*h-m*x)+r*(m*y+t*j-m*y)) =
      m*m*m*q+Z := by unfold Z;ipoly
  dsimp only at g
  rw [en,ee,eq] at g
  obtain ⟨gp,hs⟩ := homogen n e q d b k f m
  have dc := constant (m*n) (m*m*e) (m*d) (m*b) k V
  have pos := Int.mul_pos hm (show 0<d by omega)
  have z : 0≤gap (m*n+V) (m*m*e+(m*n-m*b)*V) (m*m*m*q+Z) (m*d)
      (m*b+V) (m*m*f) := by
    rcases edge with e1|e2|rest
    · apply g.2 (.inl e1) _ _ k _ pos lo hi
      · rw [dc,hs,← Int.mul_neg]; exact Int.mul_le_mul_of_nonneg_left ok (nn m)
      · rw [dc,hs];exact Int.mul_le_mul_of_nonneg_left ok' (nn m)
    · apply g.2 (.inr e2) _ _ k _ pos lo hi
      · rw [dc,hs,← Int.mul_neg]; exact Int.mul_le_mul_of_nonneg_left ok (nn m)
      · rw [dc,hs];exact Int.mul_le_mul_of_nonneg_left ok' (nn m)
    exact onBorder g.1 pos (Int.mul_nonneg (nn m) (by omega)) rest
  rw [affine,gp] at z
  have eq' : Z+(m*n*(m*b)-m*m*e-m*b*(m*b))*V = m*m*t*((s+a)*h+(r+a)*j) := by
    unfold Z V a; ipoly
  rw [eq'] at z
  have neg := Int.mul_le_mul_of_nonneg_left cost (Int.mul_nonneg (nn m) (show 0≤t by omega))
  rw [Int.mul_zero] at neg
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos hm hm) hm)
  rw [Int.mul_zero]
  omega

end GP.Tri
