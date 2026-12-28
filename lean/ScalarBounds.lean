import Triangle
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


/-- Scalar bounds for the reserved vertices and edges. t is ceil sqrt(2m),
    b is ceil sqrt(4t), c is ceil sqrt(t), P=1+c+2t+2b, D=binom(2b,2). -/
theorem coreSchedule (m t b c P D E : Nat) (hm : 650 ≤ m)
    (ht : Root (2*m) 2 t) (hb : Root (4*t) 2 b) (hc : Root t 2 c)
    (hp : P=1+c+2*t+2*b) (hd : D=B (2*b) 2)
    (lo : m*m ≤ 16*E) (hi : E+m ≤ B m 2) :
    2*b ≤ t ∧ 2*D ≤ m ∧ 2*D+P ≤ 2*m ∧ P ≤ m ∧
    32*(t*t) ≤ m*m ∧ 8*(t+1) ≤ m ∧ 5*B t 2 ≤ m*m ∧
    t*t < E-P ∧ E-P+D ≤ B m 2 ∧ c ≤ b ∧ 2*t ≤ b*c ∧
    m+3 ≤ 2*m ∧ 2*m ≤ t*t := by
  obtain ⟨_,th,tu⟩ := ht
  obtain ⟨bp,bh,bu⟩ := hb
  obtain ⟨cp,ch,cu⟩ := hc
  simp only [Nat.pow_two] at th tu bh bu ch cu
  obtain ⟨t37,mt,bt,dd⟩ := RowBounds.Digits.threshold m t b hm tu th bh
  have twoD : 2*D ≤ m := by
    have := tri (2*b)
    have aux : 2*b*(2*b-1)+2*b=2*b*(2*b) := by
      rw [← Nat.mul_succ, show (2*b-1).succ=2*b by omega]
    omega
  have cb : c ≤ b := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul (show b ≤ c-1 by omega) (show b ≤ c-1 by omega)
    omega
  have bc : 2*t ≤ b*c := by
    apply orderRoot (k:=2) (by decide)
    rw [Nat.pow_two,Nat.pow_two,
      show 2*t*(2*t)=4*t*t by change _ = 2*2*t*t; ac_rfl,
      show b*c*(b*c)=b*b*(c*c) by ac_rfl]
    exact Nat.mul_le_mul bu cu
  have sq := Nat.mul_le_mul mt mt
  rw [show 17*t*(17*t)=17*17*(t*t) by ac_rfl] at sq
  have large := Nat.mul_le_mul_left t t37
  rw [Nat.mul_comm t 37] at large
  have := tri t
  omega

theorem core650 (n E : Nat) (hn : 46945 ≤ n) (he : n ≤ E) :
    650 ≤ min (n-5) (root (9*E) 2) := by
  have h := (rootSpec (9*E) 2 (by omega) (by decide)).2.2
  rw [Nat.pow_two] at h
  have has : 650 ≤ root (9*E) 2 := by
    apply Classical.byContradiction
    intro h'
    have h1 : root (9*E) 2 ≤ 649 := by omega
    have := Nat.mul_le_mul h1 h1
    omega
  omega



theorem coreRange (n E : Nat) (hn : 46945 ≤ n) (he : n ≤ E)
    (last : E+n ≤ B (n-5) 2) :
    let m := min (n-5) (root (9*E) 2)
    650 ≤ m ∧ m*m ≤ 16*E ∧ E+m ≤ B m 2 := by
  let m := min (n-5) (root (9*E) 2)
  have bd : 650 ≤ m := core650 n E hn he
  have sm : m ≤ root (9*E) 2 := Nat.min_le_right _ _
  have aux := rootSpec (9*E) 2 (by omega) (by decide)
  have lo := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (show m-1≤root (9*E) 2-1 by omega) 2) aux.2.1
  rw [Nat.pow_two] at lo
  have sq : (m-1)*(m-1)+2*m=m*m+1 := by
    have := squared (m-1) 1
    rw [Nat.sub_add_cancel (by omega : 1≤m)] at this
    omega
  have lower := Nat.mul_le_mul_right m bd
  refine ⟨bd,by change m*m≤16*E;omega,?_⟩
  change E+m ≤ B m 2
  by_cases h : n-5 ≤ root (9*E) 2
  · have eq : m=n-5 := Nat.min_eq_left h
    rw [eq];omega
  · have eq : m=root (9*E) 2 := Nat.min_eq_right (by omega)
    have upper := aux.2.2
    rw [← eq,Nat.pow_two] at upper
    have := tri m
    omega

theorem scheduleFromOrder (n E : Nat) (hn : 46945 ≤ n) (he : n ≤ E)
    (last : E+n ≤ B (n-5) 2) :
    let m := min (n-5) (root (9*E) 2)
    let t := root (2*m) 2
    let b := root (4*t) 2
    let c := root t 2
    let P := 1+c+2*t+2*b
    let D := B (2*b) 2
    2*b ≤ t ∧ 2*D ≤ m ∧ 2*D+P ≤ 2*m ∧ P ≤ m ∧
    32*(t*t) ≤ m*m ∧ 8*(t+1) ≤ m ∧ 5*B t 2 ≤ m*m ∧
    t*t < E-P ∧ E-P+D ≤ B m 2 ∧ c ≤ b ∧ 2*t ≤ b*c ∧
    m+3 ≤ 2*m ∧ 2*m ≤ t*t := by
  let m := min (n-5) (root (9*E) 2)
  have h : 650 ≤ m ∧ m*m ≤ 16*E ∧ E+m ≤ B m 2 := coreRange n E hn he last
  have ht := rootSpec (2*m) 2 (by omega) (by decide)
  have hb := rootSpec (4*root (2*m) 2) 2 (by have := ht.1;omega) (by decide)
  exact coreSchedule m _ _ _ _ _ E h.1 ht hb (rootSpec _ _ ht.1 (by decide)) rfl rfl h.2.1 h.2.2

end GP.Digits
