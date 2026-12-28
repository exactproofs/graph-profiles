import Sectors
import Extremes
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


/-- Core data for (20). The first end is compared to every
    attainable value, also when the baselines occur in reverse order. -/
def RowCores (n p E C : Nat) : Prop :=
  ∃ (span steps : Nat) (f : Nat → Nat),
    (∀ i, i ≤ steps → CoreAt n E (p+1) span (f i)) ∧
    (∀ i, i < steps → f (i+1) ≤ f i + span + 1) ∧
    (∀ q, Row n E (p+3) q →
      f 0 ≤ q+C*n^(p+2) ∧ q ≤ f steps+C*n^(p+1)*(root n (p+2))^(p+1)) ∧
    (∀ i, i ≤ p → (i+2)*(2*E+C*n) ≤ (i+1)*(n*n) → f 0 = 0)

/-- Only the signed algebraic estimate of Proposition 14 and the
    comparison with attainable q. No assumptions on inner capacity. -/
def RowRounding (n p E C i : Nat) : Prop :=
  ∃ (u : Word) (a b plus minus : Nat),
    u.length=i ∧ a+b+total id u=n ∧ b≤a+1 ∧
    (∀ x∈u, a≤x+1 ∧ x≤a+1) ∧ minus ≤ n ∧
    elem u 2+elem u 1*(a+b)+a*b+minus=E+plus ∧
    ∀ q, Row n E (p+3) q →
      elem (a::b::u) (p+3)+minus*elem u (p+1) ≤
        q+C*n^(p+1)*(i+1)+plus*elem u (p+1)

/-- The inputs are the basic row estimates. Neither statement mentions
    the new scale, strips, simultaneous prescription or empty counts. -/
def RowInputs (p : Nat) : Prop :=
  ∃ C N, 1 ≤ C ∧ ∀ n : Nat, N ≤ n → ∀ E, E ≤ B n 2 →
    C*n < 2*E → 2*E+C*n < n*n →
    RowCores n p E C ∧
    ∀ i, p<i → 6*(i+2) ≤ n → i*(n*n) ≤ (i+1)*(2*E) →
       (i+2)*(2*E) ≤ (i+1)*(n*n) → RowRounding n p E C i

def enlarge (p C : Nat) := (C+(p+1))+C*2^(p+2)

theorem whole {n p E C : Nat} (hn : 1 ≤ n) (path7 : RowCores n p E C) :
    Window n (p+3) E (enlarge p C*n^(p+2)) (enlarge p C*n^(p+2)) := by
  obtain ⟨span,t,f,cores,step,ends,_⟩ := path7
  refine ⟨_,_,exchange11 f cores step, fun q hq => ?_⟩
  obtain ⟨left,right⟩ := ends q hq
  have large : C ≤ enlarge p C := by unfold enlarge;omega
  have le : C*2^(p+2) ≤ enlarge p C := by unfold enlarge;omega
  have r := rootBounds n (p+2) hn (by omega)
  have a := (rootSpec n (p+2) hn (by omega)).1
  have b := Nat.mul_le_mul_left ((root n (p+2))^(p+1)) a
  rw [Nat.mul_one,← Nat.pow_succ] at b
  have d := Nat.mul_le_mul_left (C*n^(p+1)) (Nat.le_trans b r.2)
  rw [show C*n^(p+1)*(2^(p+2)*n)=C*2^(p+2)*n^(p+2) by
        rw [Nat.pow_succ n (p+1)];ac_rfl] at d
  change f 0 ≤ _ ∧ q ≤ f t + span + _
  have := Nat.mul_le_mul_right (n^(p+2)) large
  have := Nat.mul_le_mul_right (n^(p+2)) le
  omega

theorem innerEdges {n i a b E plus minus : Nat} {u : Word}
    (len : u.length=i) (sz : a+b+total id u=n)
    (left : i*(n*n) ≤ (i+1)*(2*E)) (cost : minus ≤ n)
    (eq : elem u 2+elem u 1*(a+b)+a*b+minus=E+plus) :
    ∃ e, elem u 2+elem u 1*(a+b)+e=E ∧ a*b+minus=e+plus ∧ e ≤ a*b+n := by
  let base := elem u 2+elem u 1*(a+b)
  have t := leftComparison (E:=base) (e:=0) sz (Nat.add_zero _)
  rw [len,Nat.mul_zero,Nat.add_zero] at t
  have d := cancelPos (show 0<i+1 by omega) (Nat.le_trans t left)
  change base+a*b+minus = E+plus at eq
  exact ⟨E-base,by change base+_=_;omega,by omega,by omega⟩


theorem lowOfRound {n p E C U i lo : Nat} (hn : 1 ≤ n) (hu : Root n 3 U)
    (big : cutoff 1 p ≤ n) (index : i<U) (many : p<i) (size : 6*(i+2) ≤ n)
    (left : i*(n*n) ≤ (i+1)*(2*E)) (right : (i+2)*(2*E) ≤ (i+1)*(n*n))
    (good : ¬removed n U (widthK (spanL p C)*U^4) E)
    (pathLow : ∀ q, Row n E (p+3) q → lo ≤ q+C*n^(p+2))
    (data : RowRounding n p E C i) :
    Low n E p U (spanL p C) lo (enlarge p C*n^(p+1)*U) := by
  obtain ⟨u,a,b,plus,minus,len,sz,last,near,cost,eq,alg⟩ := data
  obtain ⟨e,ed,ex,round⟩ := innerEdges len sz left cost eq
  subst i
  have two : 2*n ≤ spanL p C*n*n := by
    have := Nat.mul_le_mul_right n (show 2 ≤ spanL p C by unfold spanL;omega)
    have h := Nat.mul_le_mul_left (spanL p C*n) hn
    rw [Nat.mul_one] at h
    omega
  refine Or.inr ⟨u,a,b,e,sz,ed,by omega,by omega,near,round,left,right,two,?_,?_⟩
  · have weight := weightData sz (Nat.le_of_lt many) size last near
    have span := reach (C:=C) hn weight
    have nh : n ≤ U*U*U := by simpa [Nat.pow_succ] using hu.2.2
    obtain ⟨l,h⟩ := fromStrips (L:=spanL p C) hu.1 nh sz ed (by omega)
      (by omega) near round left right good
    let R := fun j : Nat => if j=0 then spanL p C*n*n-n else n
    have fit : ∀ j, j ≤ p → total id u ≤ R j := by
      intro j _
      unfold R
      split <;> omega
    have inn := uniformInner n p (a+b) e U (spanL p C) R hu.1 nh (by omega)
      (by intro j hj; simp [R,show j≠0 by omega]) (by simp [R];omega) big l h
    have cov := boxInterval u _ _ _ _ _ fit inn
    rw [sz,ed] at cov
    have := pathLow _ (cov _ (Nat.le_refl _) (Nat.le_add_right _ _))
    omega
  · intro q hq
    have le := alg q hq
    rw [offset14 u a b e p plus minus ex] at le
    have ov := overhead (u:=u) (by omega) hn p
    have hi := Nat.mul_le_mul_left (C*n^(p+1)) (show u.length+1≤U by omega)
    have hd := Nat.mul_le_mul_left ((p+1)*n^(p+1)) hu.1
    rw [Nat.mul_one] at hd
    unfold start enlarge
    rw [Nat.add_mul _ (C*2^(p+2)),Nat.add_mul C (p+1),Nat.add_mul _ (C*2^(p+2)*_),Nat.add_mul]
    omega


theorem fromRowInputs {p : Nat} (rowEst : RowInputs p) : Prior p := by
  obtain ⟨C,N,hc,rowEst⟩ := rowEst
  refine ⟨enlarge p C, spanL p C, max N (max (cutoff 1 p) ((4*(C+6))^3+1)), ?_⟩
  intro n hn
  have pos : 1 ≤ n := by omega
  let U := root n 3
  have r : Root n 3 U := rootSpec n 3 pos (by decide)
  obtain ⟨dense,large,width⟩ := forLarge (C:=C) r (by omega)
  have hc' : C ≤ enlarge p C := by unfold enlarge;omega
  constructor
  · intro E he _
    by_cases inR : C*n < 2*E ∧ 2*E+C*n < n*n
    · exact whole pos (rowEst n (by omega) E he inR.1 inR.2).1
    have := Nat.mul_le_mul_right n hc'
    exact outskirts (by omega) (by omega) pos
  · intro E he good
    have g : ¬removed n U (widthK (spanL p C)*U^4) E := good
    obtain ⟨low,high⟩ := interior g (width _) dense
    obtain ⟨⟨span,t,f,cores,step,ends,zero⟩,rounded⟩ := rowEst n (by omega) E he low high
    refine ⟨f 0,f t+span,exchange11 f cores step,?_,?_⟩
    · intro q hq
      have up := (ends q hq).2
      have := Nat.mul_le_mul_right ((root n (p+2))^(p+1)) (Nat.mul_le_mul_right (n^(p+1)) hc')
      omega
    · obtain ⟨i,idx,l,h⟩ := sector (n:=n) (U:=U) (E:=E) (fun u => g (Or.inl u))
      have fit : 6*(i+2) ≤ n := by omega
      by_cases inside : p<i
      · exact lowOfRound pos r (by omega) idx inside fit l h g
          (fun q hq => (ends q hq).1) (rounded i inside fit l h)
      left
      apply zero i (by omega)
      have sep : ¬strip n (widthK (spanL p C)*U^4) (i+1) E :=
        fun e => g (Or.inr ⟨i+1,by omega,e⟩)
      unfold strip at sep
      rw [show i+1+1=i+2 by rfl] at sep
      have := Nat.mul_le_mul_left (i+2) (width (spanL p C))
      rw [Nat.mul_add]
      omega

theorem missingFromRows {p : Nat} (rowEst : RowInputs p) :
    AtMost (fun n => H n (p+3)) (rate p) := holesRate (fromRowInputs rowEst)

end GP.Digits
