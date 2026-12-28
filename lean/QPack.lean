import QMom
import QChord

noncomputable section
namespace GP.Q
open GP GP.Rows
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


def Y (w : Pop) (a : ℝ) := tot w (fun z => (a-z)^2)
def G (w : Pop) (a L : ℝ) := tot w (fun z => poly L (a-z))

theorem expanded (R : Relation) {w : Pop} (c : full R w) (a : ℝ) :
    Y w a=w.length*a^2-2*a*mass w+power w 2 ∧
    G w a (4*mass w-12*a)=w.length*poly (4*mass w-12*a) a+
      energy4 (mass w) (num R w 2) (num R w 4) a := by
  have identity (v : Pop) (L : ℝ) :
      Y v a=v.length*a^2-2*a*mass v+power v 2 ∧
      G v a L=v.length*poly L a+3*power v 4-(L+12*a)*power v 3+
        (3*a*L+18*a^2)*power v 2-(12*a^3+3*a^2*L)*mass v := by
    induction v with
    | nil => simp [power,Y,G,tot]
    | cons p v h =>
      have pe (k : ℕ) : power (p::v) k=p.2^k+power v k := by simp [power,tot]
      rw [show Y (p::v) a=(a-p.2)^2+Y v a by simp [Y,tot],
          show G (p::v) a L=poly L (a-p.2)+G v a L by simp [G,tot],
          List.length_cons,mass_cons,h.1,h.2,pe,pe,pe]
      push_cast;unfold poly
      constructor <;> ring
  obtain ⟨le,ge⟩ := identity w (4*mass w-12*a)
  obtain ⟨e,_,q⟩ := moments R c
  refine ⟨le,?_⟩
  rw [ge]
  unfold energy4; rw [e,q]
  ring

theorem collect {L x a : ℝ} (l : 0≤L) (p : 0<a) (o : 0≤x)
    (w : Pop) (ok : OK w) (extra : ∀ q∈w, -a≤a-q.2 ∨ -L≤3*(a-q.2)) :
    ∃ i : ℕ, G w a L-i*poly L a ≤ sl L x*(Y w a-i*a^2) ∧
      G w a L-i*poly L a ≤ su L a x*(Y w a-i*a^2) := by
  induction w with
  | nil => exact ⟨0,by simp [G,Y,tot]⟩
  | cons q w ih =>
    obtain ⟨i,u,v⟩ := ih (ok_tail ok) (fun y hy => extra y (by simp [hy]))
    obtain ⟨j,r,s⟩ := chord (y:=a-q.2) l p o (sub_le_self _ (ok q (by simp))) (extra q (by simp))
    refine ⟨i+j,?_⟩
    rw [show Y (q::w) a=(a-q.2)^2+Y w a by simp [Y,tot],
        show G (q::w) a L=poly L (a-q.2)+G w a L by simp [G,tot]]
    push_cast
    constructor
    · linarith only [u,r]
    · linarith only [v,s]

theorem packed {a x L : ℝ} {m i s : ℕ} (p : 0<a) (o : 0≤x) (u : x≤a) (l : 0≤L)
    {g y : ℝ} (eq : y=x^2+((m:ℝ)-s-1)*a^2)
    (r : g-i*poly L a ≤ sl L x*(y-i*a^2)) (t : g-i*poly L a ≤ su L a x*(y-i*a^2)) :
    g≤poly L x+((m:ℝ)-s-1)*poly L a := by
  rw [eq] at r t
  have c : sl L x*x^2=poly L x := by unfold sl poly;ring
  by_cases le : i+s+1≤m
  · have step : sl L x*a^2≤poly L a := by
      unfold sl poly
      linarith only [show 0≤(a-x)*(3*(a+x)+L)*a^2 from
        mul_nonneg (mul_nonneg (sub_nonneg.mpr u) (by positivity)) (by positivity)]
    have h : 0≤(m:ℝ)-s-1-i := by
      have h' : (i:ℝ)+s+1≤m := by exact_mod_cast le
      linarith
    linarith only [c,r,mul_le_mul_of_nonneg_left step h]
  have pos : 0<a+x := by linarith
  have slope : su L a x*(x^2-a^2)=poly L x-poly L a := by
    unfold su poly; field_simp;ring
  have step : poly L a≤su L a x*a^2 := by
    apply le_of_mul_le_mul_left _ pos
    unfold su poly
    field_simp
    linarith only [show 0≤3*a^3*x^2+3*a^2*x^3+L*a^2*x^2 by positivity]
  have h : 0≤(i:ℝ)+s-m := by
    have h' : (m:ℝ) ≤ i+s := by exact_mod_cast (show m ≤ i+s by omega)
    linarith
  linarith only [t,slope,mul_le_mul_of_nonneg_left step h]

end GP.Q
