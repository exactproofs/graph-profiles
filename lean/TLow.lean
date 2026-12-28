import TGround
import TPeak
namespace GP.Digits.Tall
open GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


namespace Tower
variable {n k W : Nat} {D : Tower n k W} {R S T : Relation}

def NearLow (n k E : Nat) := (k+1)*(2*E+2*((aux k+3)*n)) ≤ k*(n*n)
theorem origin {E z : Nat} (h : D.Concrete)
    (marker : Marker n k E z) :
    ∃ S, D.Cross S ∧ E≤c S D.w 2+(aux k+1)*n ∧
      c S D.w (k+2) ≤ z+n^(k+1) ∧
      (NearLow n k E → D.base S=0 ∧ E+n ≤ c S D.w 2) := by
  have ord := D.size.ord
  have t := topPos D.size.large
  have xs := D.size.small
  have nbig : 10 ≤ n := by omega
  have kn : k≤n := by have l := xs; unfold aux depth at l;omega
  rw [Nat.succ_mul]
  cases marker with
  | zero low =>
    obtain ⟨a,u,s⟩ := initialStage n k
    obtain ⟨S,cr,le,cnt⟩ := plant h s (Nat.le_refl k)
    have eq : elem (a::0::u) (k+2) = 0 := by
      rw [elemStep,elemStep,elemStep,Nat.zero_mul,Nat.zero_mul,
        vanish u (k+2) (by rw [s.len];omega),vanish u (k+1) (by rw [s.len];omega),
        Nat.mul_zero]
    have cost := balancedLevel s low
    have base := noBase cr (Nat.eq_zero_of_le_zero (by rw [eq] at cnt;exact cnt))
    refine ⟨S,cr,by omega,by omega,fun z => ⟨base,?_⟩⟩
    have j := balancedLevel (E:=E+(aux k+3)*n) s (by
      unfold NearLow at z
      rw [show 2*(E+(aux k+3)*n)=2*E+2*((aux k+3)*n) by omega];exact z)
    rw [Nat.add_mul] at j
    omega
  | @positive i M a b f u above ki idx l r p lo cut =>
    obtain ⟨S,cr,le,cnt⟩ := plant h p.stage ki
    have eq := p.edges
    refine ⟨S,cr,by omega,?_,?_⟩
    · have upper := elemUpper (n:=n) (u:=u) (by have := p.stage.sz;omega) k
      have bound := Nat.mul_le_mul (show f≤n by have := p.reserve;have := p.stage.sz;omega) upper
      rw [Nat.mul_comm n,←Nat.pow_succ] at bound
      simp only [Nat.succ_eq_add_one] at bound
      omega
    · intro z
      unfold NearLow at z
      have := Nat.mul_le_mul_left (k+1) (show 2*E ≤ 2*E+2*((aux k+3)*n) by omega)
      omega


def lowerC (k : Nat) := aux k+1+(aux k+2)*aux k

theorem minimum {E z : Nat} (h : D.Concrete)
    (lo : 2*(bar k W*bar k W) ≤ E) (hi : E+(aux k+20)*n ≤ B n 2)
    (marker : Marker n k E z) :
    ∃ S, D.Accept S ∧ c S D.w 2+D.pay=E ∧
      D.base S ≤ z+lowerC k*n^(k+1) ∧ (NearLow n k E → D.base S=0) := by
  obtain ⟨R,cr,ed,b,z⟩ := origin h marker
  obtain ⟨S,ok,count,low,_⟩ := tune (space h lo hi) cr
  have fix := (D.costN R).1
  refine ⟨S,ok,count,?_,?_⟩
  · have := (D.initialBound R).2
    rw [Nat.succ_mul] at ed
    have a := Nat.mul_le_mul_right (aux k*n^k)
      (show E+c R D.fix 2-(c R D.w 2+D.pay)≤(aux k+2)*n by rw [Nat.add_mul];omega)
    rw [show (aux k+2)*n*(aux k*n^k)=(aux k+2)*aux k*n^(k+1) by rw [Nat.pow_succ];ac_rfl] at a
    unfold lowerC
    rw [Nat.add_mul,Nat.succ_mul]
    omega
  · intro empty
    obtain ⟨zero,exactE⟩ := z empty
    rw [Nat.sub_eq_zero_of_le (by omega : E+c R D.fix 2 ≤ c R D.w 2+D.pay),Nat.zero_mul] at low
    omega
end Tower

def sparseC (k : Nat) := (4*(k+2)*loss k)^(k+2)*(2^(k+1))^k

theorem sparse {n k W E q : Nat} (m : Size n k W) (low : E < 2*(bar k W*bar k W))
    (row : Row n E (k+2) q) : q ≤ sparseC k*n^k*(root n (k+1))^k := by
  obtain ⟨a,r,h,e⟩ := splitEdges E
  have cap := Nat.le_trans (upperRow h e row)
    (Nat.add_le_add_left (mono (Nat.le_of_lt h) (k+1)) (B a (k+2)))
  rw [← pascal] at cap
  obtain ⟨_,sm,pos⟩ := Tower.reserved m
  have ab : a+1 ≤ 4*bar k W := by
    have := tri a
    have l := Nat.mul_le_mul_right (bar k W) pos
    rw [Nat.one_mul] at l
    by_cases large : 4*bar k W ≤ a
    · have cmp := Nat.mul_le_mul large large
      rw [show 4*bar k W*(4*bar k W)=16*(bar k W*bar k W) by
           change _=4*4*(bar k W*bar k W);ac_rfl] at cmp
      have g := Nat.mul_le_mul_right a (show 4 ≤ a by omega)
      omega
    omega
  have big : a+1≤4*(k+2)*loss k*(root n (k+1))^k := by
    apply Nat.le_trans ab
    unfold bar
    rw [Nat.mul_assoc 4 _ (loss k),Nat.mul_assoc 4,Nat.mul_assoc (k+2)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m.gap)
  apply Nat.le_trans cap
  apply Nat.le_trans (mono big _)
  apply Nat.le_trans (Examples.bPow _ _)
  rw [Nat.mul_pow,Nat.pow_succ ((root n (k+1))^k) (k+1),←Nat.pow_mul (root n _),
    Nat.mul_comm k (k+1),Nat.pow_mul (root n _)]
  have rb := Nat.pow_le_pow_left (rootBounds n (k+1) (by omega) (by omega)).2 k
  rw [Nat.mul_pow] at rb
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ rb))
  unfold sparseC
  exact Nat.le_of_eq (by ac_rfl)

theorem short {n E p W : Nat} (m : Size n (p+1) W)
    (low : E < 2*(bar (p+1) W*bar (p+1) W)) : RowCores n p E (sparseC (p+1)) := by
  let a := 2*bar (p+1) W
  let R := edges (rectangle a E)
  have size := m.small
  have pos := topPos m.large
  have room := Nat.mul_le_mul_right (bar (p+1) W) (show 2≤p+1+2 by omega)
  have small : E ≤ a*a := by
    unfold a
    rw [show 2*bar (p+1) W*(2*bar (p+1) W)=4*(bar (p+1) W*bar (p+1) W) by
           change _=2*2*(bar (p+1) W*bar (p+1) W);ac_rfl]
    omega
  obtain ⟨e,none⟩ := rectangleCount a a E
  rw [Nat.min_eq_left small] at e
  have core := emptyCore R (desc (a+a)) n E (p+1) (by omega)
    (by rw [descLen];unfold a;omega) e (none _ (by omega))
  refine ⟨0,0,fun _ => 0,fun _ _ => core,fun _ _ => Nat.zero_le _,
    fun q hq => ⟨Nat.zero_le _,?_⟩,fun _ _ _ => rfl⟩
  rw [Nat.zero_add]
  exact sparse m low hq

end GP.Digits.Tall
