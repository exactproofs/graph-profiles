import Index
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


/-- Lower inequality only, in the range from Theorem 1.2 and
formula (1). All variables refer to the unweighted finite graph.
No reference to a core, a rounding witness or a gap estimate. -/
def FiniteMinimumLaw (n d : Nat) : Prop :=
  ∀ (i E a b r : Nat) (u : Word),
    d ≤ i+2 → i+2 ≤ n →
    (∀ v : Word, v.length=i+1 → total id v=n → elem v 2 < E) →
    (∃ v : Word, v.length=i+2 ∧ total id v=n ∧ Flat v ∧ E ≤ elem v 2) →
    1 ≤ b → b ≤ a → u.length=i → a+b+total id u=n →
    (∀ x∈u, a≤x ∧ x≤a+1) →
    (∀ h : Nat, h<b → ∀ v : Word, v.length=i+1 → total id v+h=n →
        elem (h::v) 2 < E) →
    elem (a::b::u) 2=E+r → r+b ≤ a →
    ∀ q, Row n E d q → elem (a::b::u) d ≤ q+r*elem u (d-2)

theorem lowerFormula {n p : Nat} (law : FiniteMinimumLaw n (p+3)) :
    NamedMinimum n (p+3) := by
  intro i E a b u r pt last size
  refine ⟨_,pointRow pt p,pointIdentity pt p,?_⟩
  intro q hq
  have cmp := law i E a b r u size (enoughVertices pt last) (strictlyAboveTuran pt last)
    (upperTuran pt) last pt.stage.last pt.stage.len pt.stage.sz pt.stage.bal
    (fun h hh => firstThreshold pt hh) pt.edges (by have := pt.reserve;omega) q hq
  rw [show p+3-2=p+1 by omega] at cmp
  omega

theorem lawEquivalent {n p : Nat} :
    FiniteMinimumLaw n (p+3) ↔ Canonical n (p+3) := by
  refine ⟨fun h => fromNamed (lowerFormula h),fun ext => ?_⟩
  intro i E a b r u _ _ _ _ last bound len sz near _ e gap
  have pt : Point n i E a b u r :=
    ⟨⟨len,sz,bound,near⟩,e,by omega,by omega⟩
  exact ext i E a b u r pt (by omega)

theorem allRows {p : Nat} (hp : p ≤ 1)
    (law : ∃ N, ∀ n : Nat, N ≤ n → FiniteMinimumLaw n (p+3)) :
    AtMost (fun n => H n (p+3)) (smallRate p) := by
  obtain ⟨N,g⟩ := law
  exact fullFromMinimum hp ⟨N,fun n h => lowerFormula (g n h)⟩

end GP.Digits.Next
