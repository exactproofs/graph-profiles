import Result
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem sweep {n E p z : Nat} (hp : p≤1) (big : cutoff34≤n)
    (hi : E+20*n≤B n 2) (m : Marker n (p+1) E z) :
    ∃ l h, Covers (Row n E (p+3)) l h ∧
      l ≤ z+C34*n^(p+2) ∧ (Layout.NearZero n (p+1) E → l=0) ∧
      ∀ q, Row n E (p+3) q → q ≤ h+C34*n^(p+1)*(root n (p+2))^(p+1) := by
  obtain ⟨W,a⟩ := measure n (p+1) big (by omega)
  by_cases cost : 21*(side W*side W) ≤ E
  · obtain ⟨D,d⟩ := Layout.concreteExists a
    obtain ⟨R,ok,ed,low,zero⟩ := Layout.minimum d cost hi m
    obtain ⟨T,tar,cnt,up⟩ := Layout.maximum d cost hi
    obtain ⟨t,f,first,last,cores,j⟩ := Layout.pathOf ok tar ed cnt a.jump
    have path := exchange11 f cores j
    rw [first,last] at path
    refine ⟨_,_,path,low,zero,fun q hq => ?_⟩
    exact Nat.le_trans (up q hq) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  · obtain ⟨span,t,f,cores,j,up,z⟩ := shortPath a (Nat.lt_of_not_ge cost)
    have path := exchange11 f cores j
    -- The short path has the single baseline zero by construction.
    have low0 : f 0=0 := by
      apply z p (Nat.le_refl p)
      have := a.small
      have := sidePos a.large
      have big' : 10*C34≤n := Nat.le_trans (by decide : 10*C34≤cutoff34) big
      have g := Nat.mul_le_mul_right n big'
      rw [Nat.mul_assoc] at g
      have t := Nat.mul_le_mul a.small a.small
      rw [show 100000*side W*(100000*side W) = 10000000000*(side W*side W)
        by change _=100000*100000*(side W*side W);ac_rfl] at t
      rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> omega
    exact ⟨_,_,path,by omega,fun _ => low0,
      fun q hq => Nat.le_trans (up q hq).2 (Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩

theorem beyondTop {n i E U : Nat} (left : i*(n*n) ≤ (i+1)*(2*E))
    (no : ¬top n U E) : i<U := by
  unfold top at no
  apply Classical.byContradiction
  intro small
  have cmp := Nat.mul_le_mul_right (n*n-2*E) (show U≤i by omega)
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at cmp
  rw [Nat.succ_mul] at left no
  omega

theorem linkBox {n E p U l h i M a b f : Nat} {u : Word}
    (hn : 1≤n) (rootU : Root n 3 U) (large : 6*(U+1)≤n) (big : cutoff 1 p≤n)
    (ok : ¬removed n U (widthK (spanL p C34)*U^4) E)
    (many : p+1≤i)
    (left : i*(n*n) ≤ (i+1)*(2*E)) (right : (i+2)*(2*E) ≤ (i+1)*(n*n))
    (pt : Point n i M a b u f) (le : M≤E) (gap : E≤M+(i+1))
    (cov : Covers (Row n E (p+3)) l h)
    (low : l ≤ (elem (a::b::u) (p+3)-f*elem u (p+1))+C34*n^(p+2)) :
    ∃ B, Covers (Row n E (p+3)) B h ∧
        B ≤ (elem (a::b::u) (p+3)-f*elem u (p+1))+(p+2)*n^(p+1)*U := by
  have idx : i<U := beyondTop left (fun r => ok (Or.inl r))
  have sz := pt.stage.sz
  have last : b≤a+1 := Nat.le_trans pt.stage.last (Nat.le_succ _)
  have near : ∀ x∈u, a≤x+1 ∧ x≤a+1 := by
    intro x hx
    have := pt.stage.bal x hx
    omega
  have eq := pt.edges
  rw [partCount] at eq
  have len := pt.stage.len
  obtain ⟨e,ed,ex,round⟩ := innerEdges (plus:=f) (minus:=E-M)
    len sz left (by omega) (by omega)
  have diff := offset14 u a b e p f (E-M) ex
  have bw := weightData sz (p:=p) (by omega) (by omega) last near
  have span := reach (C:=C34) hn bw
  have nh : n ≤ U*U*U := by simpa [Nat.pow_succ] using rootU.2.2
  subst i
  obtain ⟨cap,room⟩ := fromStrips (L:=spanL p C34) rootU.1 nh sz ed (by omega)
    (by omega) near round left right ok
  have two : 2*n ≤ spanL p C34*n*n := by
    have := Nat.mul_le_mul_right n (show 2 ≤ spanL p C34 by unfold spanL;omega)
    have t := Nat.mul_le_mul_left (spanL p C34*n) hn
    rw [Nat.mul_one] at t
    omega
  let R := fun j : Nat => if j=0 then spanL p C34*n*n-n else n
  have fit : ∀ j, j ≤ p → total id u ≤ R j := by
    intro j _
    unfold R
    split <;> omega
  have inn := uniformInner n p (a+b) e U (spanL p C34) R rootU.1 nh (by omega)
    (by intro j hj; simp [R,show j≠0 by omega]) (by simp [R];omega) big cap room
  have box := boxInterval u _ _ _ _ _ fit inn
  rw [sz,ed] at box
  have extra := Nat.mul_le_mul (show E-M≤U by omega) (elemUpper (u:=u) (n:=n) (by omega) (p+1))
  have ov := overhead (u:=u) (by omega) hn p
  have wide := Nat.mul_le_mul_left ((p+1)*n^(p+1)) rootU.1
  rw [Nat.mul_one] at wide
  refine ⟨_,meet box cov ?_,?_⟩
  · rw [show R 0=spanL p C34*n*n-n from rfl]
    unfold start
    omega
  · unfold start
    rw [Nat.succ_mul (p+1),Nat.add_mul _ (n^(p+1)) U,Nat.mul_comm (n^(p+1)) U]
    omega

end GP.Digits.Next
