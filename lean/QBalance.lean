import QFlat
import QCurve

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


structure Data (i : ℕ) (n b w m2 m3 m4 l1 l2 : ℝ) : Prop where
  edges : m2 = edge n i (n-b) - ((i:ℝ)+1)*w*(1-w)/2
  tri : let A := (n-b)*u i
        let V := ((i:ℝ)+1)*w*(1-w)
        g false n i (n-b)-6*m3=3*(n-2*A)*V-2*V*(1-2*w)
  quad : let A := (n-b)*u i
         let V := ((i:ℝ)+1)*w*(1-w)
         g true n i (n-b)-24*m4=
           6*(n-b-2*A)*(n+b-3*A)*V-8*(n-3*A)*(1-2*w)*V-3*V^2+6*(1-3*w+3*w^2)*V
  first : slope false i (n-b)-6*l1= -6*w
  second : let A := (n-b)*u i
           let V := ((i:ℝ)+1)*w*(1-w)
           slope true i (n-b)-24*l2= -24*(n-b-2*A)*w-24*w^2+12*V
theorem balanceId (i : ℕ) (a b w : ℝ) :
    let s := (i:ℝ)+1
    let z := s*w
    Data i (s*(a+w)+b) b w
      (e2 s a z+b*(s*a+z)) (e3 s a z+b*e2 s a z) (e4 s a z+b*e3 s a z)
      (i*a+z) (e2 i a z) := by
  dsimp only
  constructor <;> norm_num [g,amp,slope,u,edge,e2,e3,e4,choose2,choose3,choose4] <;> field_simp <;> ring

theorem dataOf {n i E a b r : ℕ} {v : Word} (p : Point n i E a b v r) :
    ∃ w : ℝ, 0≤w ∧ w≤1 ∧ (n:ℝ)=((i:ℝ)+1)*(a+w)+b ∧
      Data i n b w (E+(r:ℝ)) (elem (a::b::v) 3) (elem (a::b::v) 4) (elem v 1) (elem v 2) := by
  obtain ⟨z,l,h,c⟩ := flatCounts v a p.stage.bal
  rw [p.stage.len] at c h
  let w := z/((i:ℝ)+1)
  have sw : ((i:ℝ)+1)*w=z := by unfold w; field_simp
  have H := grow c a (Or.inl rfl)
  rw [add_sub_cancel_right] at H
  have sz : (n:ℝ)=((i:ℝ)+1)*(a+w)+b := by
    have e : (elem (a::v) 1:ℝ)+b=n := by
      exact_mod_cast (show elem (a::v) 1+b=n by
        rw [GP.Digits.first];change total id v+a+b=n;have := p.stage.sz;omega)
    rw [H.one] at e
    rw [mul_add,sw];linarith
  refine ⟨w,by unfold w;positivity,(div_le_one (by positivity : 0<(i:ℝ)+1)).mpr (by linarith),sz,?_⟩
  have D := balanceId i a b w
  dsimp only at D
  rw [←sz,sw] at D
  have step (k : ℕ) : (elem (a::b::v) (k+1):ℝ)=elem (a::v) (k+1)+(b:ℝ)*elem (a::v) k := by
    rw [elemPerm (List.Perm.swap b a v),elemStep];push_cast;rfl
  have m : (E:ℝ)+r=elem (a::b::v) 2 := by exact_mod_cast p.edges.symm
  rw [m,step 1,step 2,step 3]
  norm_num at D ⊢
  rw [c.one,c.two,H.one,H.two,H.three,H.four]
  exact D
end GP.Q
