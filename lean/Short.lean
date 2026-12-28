import LowEnd
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem sparseSharp {n k W E q : Nat} (m : Measure n k W) (low : E < 21*(side W*side W))
    (row : Row n E (k+2) q) : q ≤ C34*n^k*(root n (k+1))^k := by
  obtain ⟨a,r,h,e⟩ := splitEdges E
  have cap := Nat.le_trans (upperRow h e row)
    (Nat.add_le_add_left (mono (Nat.le_of_lt h) (k+1)) (B a (k+2)))
  rw [← pascal] at cap
  have pos := sidePos m.large
  have ab : a+1 ≤ 10*side W := by
    have := tri a
    have l := Nat.mul_le_mul_right (side W) pos
    rw [Nat.one_mul] at l
    by_cases large : 10*side W ≤ a
    · have cmp := Nat.mul_le_mul large large
      rw [show 10*side W*(10*side W)=100*(side W*side W) by
           change _=10*10*(side W*side W);ac_rfl] at cmp
      have g := Nat.mul_le_mul_right a (show 10 ≤ a by omega)
      omega
    omega
  apply Nat.le_trans cap
  apply Nat.le_trans (mono ab _)
  apply Nat.le_trans (Examples.bPow _ _)
  rw [Nat.mul_pow]
  have t := sidePos m.large
  have sm := m.small
  have rb := (rootBounds n (k+1) (by omega) (by omega)).2
  have pal := Nat.pow_le_pow_left m.loss (k+1)
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm k (k+1),Nat.pow_mul (root n _)] at pal
  have b := Nat.pow_le_pow_left rb k
  rw [Nat.mul_pow] at b
  have le := Nat.le_trans pal (Nat.mul_le_mul_left _ b)
  rw [Nat.pow_succ (side W) (k+1)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul le m.loss))
  rw [show 10^(k+2)*(256^(k+1)*((2^(k+1))^k*n^k)*(256*(root n (k+1))^k))=
          (10^(k+2)*256^(k+1)*(2^(k+1))^k*256)*n^k*(root n (k+1))^k by ac_rfl]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by rcases m.order with rfl|rfl <;> decide))

theorem emptyCore (R : Relation) (w : Word) (n E k : Nat) (pk : 1≤k)
    (len : w.length+3 ≤ n) (ed : c R w 2=E) (none : c R w (k+2)=0) :
    CoreAt n E k 0 0 := by
  have av : Available w [] := by
    refine ⟨fun _ => false,?_⟩
    rw [show w.filter (fun _ => false)=[] from
      List.filter_eq_nil_iff.mpr (fun x _ => by decide)]
  have g (a : Nat) : Groups R 0 a [] := by
    induction a with
    | zero => exact .empty
    | succ a ih => exact Groups.more (u:=[]) (Nat.zero_le _) (by simp [Joined]) ih
  refine ⟨R,w,[],[],0,[],0,0,⟨pk,.nil,?_,True.intro,by decide,by simp [Joined],g _,?_,?_⟩,
    len,?_,?_,Nat.zero_le _⟩
  · intro j hj
    have e : j=0 := Nat.eq_zero_of_le_zero hj
    exact ⟨[],e.symm,by simp [Independent],av⟩
  · rw [small (by simp;omega)]
    exact Nat.zero_le _
  · intro l r e
    have eq := congrArg List.length e
    rw [List.length_append,List.length_nil] at eq
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length=0),
      List.eq_nil_of_length_eq_zero (by omega : r.length=0)]
    exact ⟨av,av⟩
  · simpa [GP.Rows.extra,GP.Rows.budget] using ed
  · simp [baseline,none]

theorem shortPath {n E p W : Nat} (m : Measure n (p+1) W)
    (low : E < 21*(side W*side W)) : RowCores n p E C34 := by
  let a := 5*side W
  let R := edges (rectangle a E)
  have size := m.small
  have pos := sidePos m.large
  have small : E ≤ a*a := by
    unfold a
    rw [show 5*side W*(5*side W)=25*(side W*side W) by
           change _=5*5*(side W*side W);ac_rfl]
    omega
  obtain ⟨e,none⟩ := rectangleCount a a E
  rw [Nat.min_eq_left small] at e
  have core := emptyCore R (desc (a+a)) n E (p+1) (by omega)
    (by rw [descLen];unfold a;omega) e (none _ (by omega))
  refine ⟨0,0,fun _ => 0,fun _ _ => core,fun _ _ => Nat.zero_le _,
    fun q hq => ⟨Nat.zero_le _,?_⟩,fun _ _ _ => rfl⟩
  rw [Nat.zero_add]
  exact sparseSharp m low hq

end GP.Digits.Next
