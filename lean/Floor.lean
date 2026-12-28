import Knot
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem onePair {R S : Relation} {w : Word} {x y : Nat}
    (h : Change R S x y) (nd : w.Nodup) (hx : x∈w) (hy : y∈w) : Adds ⟨R,w⟩ ⟨S,w⟩ := by
  have yp := (List.mem_erase_of_ne (Ne.symm h.ne)).mpr hy
  let u := (w.erase x).erase y
  have p : w.Perm (x::y::u) :=
    (List.perm_cons_erase hx).trans (List.Perm.cons x (List.perm_cons_erase yp))
  obtain ⟨xn,tail⟩ := List.nodup_cons.mp (p.nodup nd)
  have yn := (List.nodup_cons.mp tail).1
  have xn' : x∉u := fun hu => xn (List.mem_cons_of_mem _ hu)
  have hy' : y∉x::u := by simp [yn,Ne.symm h.ne]
  have change : Insert R S x y u := by
    refine ⟨h.on,h.off,?_,?_⟩
    · intro a ha b hb
      apply h.rest
      have aa : a≠y := fun e => hy' (e ▸ ha)
      have bb : b≠y := fun e => hy' (e ▸ hb)
      unfold pair; omega
    · intro a ha b hb
      apply h.rest
      have aa : a≠x := fun e => xn (e ▸ ha)
      have bb : b≠x := fun e => xn (e ▸ hb)
      unfold pair; omega
  exact ⟨x,y,u,p,p,change⟩

def blank : Relation := ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩

theorem rowDown {n m E q k : Nat} (h : Row n E (k+2) q) (le : m ≤ E) :
    ∃ r, Row n m (k+2) r ∧ r ≤ q := by
  obtain ⟨G,sz,e,t⟩ := h
  let w := desc n
  have nd : w.Nodup := distinctDesc n
  have len : w.length=n := descLen n
  obtain ⟨f,eq⟩ := matchLabels w G.w nd (len.trans sz.symm)
  let R := pull f G.rel
  have ct (j : Nat) : c R w j=c G.rel G.w j := by
    have rr := relabel R G.rel f (fun _ _ => rfl) w j
    rw [eq] at rr
    exact rr.symm
  have zero : c blank w 2=0 := independentZero (R:=blank) (u:=w) (fun _ _ _ _ => rfl) (by decide)
  suffices down : ∀ a : Nat, ∀ T : Relation, c T w 2=m+a →
      ∃ S : Relation, c S w 2=m ∧ c S w (k+2) ≤ c T w (k+2) by
    obtain ⟨S,ee,small⟩ := down (E-m) R (by rw [ct,e];omega)
    exact ⟨_,⟨⟨S,w⟩,len,ee,rfl⟩,Nat.le_trans small (Nat.le_of_eq ((ct _).trans t))⟩
  intro a
  induction a with
  | zero => intro T h; exact ⟨T,h,Nat.le_refl _⟩
  | succ a ih =>
    intro T h
    obtain ⟨x,hx,y,hy,yes,_⟩ := witnessEdge T blank w (by omega)
    have cut := cutEdge yes
    have dec := (cut.effect nd hx hy).1
    obtain ⟨S,edge,le⟩ := ih (setEdge T x y false) (by omega)
    exact ⟨S,edge,Nat.le_trans le ((onePair cut nd hx hy).effect k).1⟩

/-- Only the lower side of the canonical extremal formula.
    This is an explicit hypothesis, not a local axiom. -/
def Canonical (n d : Nat) : Prop :=
  ∀ i E a b u r, Point n i E a b u r → 1 ≤ a →
    ∀ q, Row n E d q → elem (a::b::u) d ≤ q+r*elem u (d-2)

theorem upperSize (a : Nat) (u : Word) (h : ∀ x∈u, x≤a+1) :
    total id u ≤ u.length*(a+1) := by
  induction u with
  | nil => simp [total]
  | cons x u ih =>
    have t := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    rw [List.length_cons,Nat.succ_mul]
    change total id u+x ≤ _
    omega

theorem pointPositive {n i a b : Nat} {u : Word} (s : Stage n i a b u)
    (big : i+2 ≤ n) : 1 ≤ a := by
  have := upperSize a u (fun x hx => (s.bal x hx).2)
  have := s.last
  have := s.sz
  have := s.len
  by_cases z : a=0
  · subst a
    simp only [Nat.zero_add,Nat.mul_one] at *
    omega
  omega

theorem toRound {n E p C i : Nat} (ext : Canonical n (p+3))
    (cp : 1≤C) (big : 6*(i+2) ≤ n)
    (left : i*(n*n) ≤ (i+1)*(2*E)) (right : (i+2)*(2*E) ≤ (i+1)*(n*n)) :
    RowRounding n p E C i := by
  obtain ⟨a,b,u,M,r,pt,l,gap,alt⟩ := pointExists n i E left right
  have s := pt.stage
  have pos := pointPositive s (by omega)
  have cost : elem u (p+1) ≤ n^(p+1) := by
    have aux (j : Nat) : elem u j ≤ n^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.pow_succ,Nat.mul_comm]
        exact Nat.le_trans (elemRatio u j) (Nat.mul_le_mul (by have := s.sz;omega) ih)
    exact aux _
  have x := s.last
  refine ⟨u,a,b,r,E-M,s.len,s.sz,by omega,?_,by omega,?_,?_⟩
  · intro j hj
    have := s.bal j hj
    omega
  · have eq := pt.edges
    rw [partCount] at eq
    omega
  · intro q hq
    obtain ⟨y,hy,yl⟩ := rowDown (k:=p+1) hq l
    have le := ext _ _ _ _ _ _ pt pos y hy
    rw [show p+3-2=p+1 by omega] at le
    have small : E-M ≤ i+1 := by omega
    have md := Nat.mul_le_mul small cost
    have bigger := Nat.mul_le_mul_right (n^(p+1)) cp
    rw [Nat.one_mul] at bigger
    have high := Nat.mul_le_mul_right (i+1) bigger
    rw [Nat.mul_comm (i+1)] at md
    omega

end GP.Digits.Next
