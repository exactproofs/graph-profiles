import Tile
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000

open RowBounds.Digits hiding rectangle digits

theorem sides (s e j : Nat) (hs : s*s ≤ e) (ht : e < (s+1)*(s+1))
    (hj : 4*e ≤ j*j) : 2*s ≤ j ∧ e ≤ (j-s)*s := by
  have hh : 2*s ≤ j := by
    apply Classical.byContradiction
    intro h
    have lt := Nat.mul_lt_mul_of_lt_of_lt (show j < 2*s by omega) (show j < 2*s by omega)
    rw [show 2*s*(2*s)=2*2*(s*s) by ac_rfl] at lt
    omega
  refine ⟨hh,?_⟩
  by_cases h : j ≤ 2*s+1
  · have eq : j/2=s := by omega
    have b := balanced j
    rw [eq,Nat.mul_comm s (j-s)] at b
    omega
  · have h' := Nat.mul_le_mul_right s (show s+2 ≤ j-s by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at h' ht
    omega

theorem costStrip (l q v f e s : Nat) (hl : 0 < l) (hls : 2*l ≤ s)
    (hs : s*s ≤ e) (hw : 4*(v+helpers l q) ≤ s) (hf : f ≤ v*v) :
    f + spokes l q + l*s ≤ e := by
  have h1 := Nat.mul_le_mul_right s hls
  have hv : 4*v ≤ s := by omega
  have h2 := Nat.mul_le_mul hv hv
  have h3 := Nat.mul_le_mul hls (show 4*helpers l q ≤ s by omega)
  have h4 := spoke_bound l q hl
  rw [Nat.mul_assoc] at h1
  rw [show 4*v*(4*v) = 4*4*(v*v) by ac_rfl] at h2
  rw [show 2*l*(4*helpers l q) = 4*(2*l*helpers l q) by ac_rfl] at h3
  omega

/-- Only integral size and capacity conditions. s is floor(sqrt e).
    Use s columns so the first l rows are full, including the forced square. -/
theorem finish (A : Graph) (r e s l q : Nat)
    (hl : 0 < l) (hls : 2*l ≤ s) (hs : s*s ≤ e) (ht : e < (s+1)*(s+1))
    (hw : 4*(A.size+helpers l q) ≤ s)
    (hj : 4*e ≤ (r-(A.size+helpers l q))*(r-(A.size+helpers l q))) :
    ∃ G : Graph, G.size = r ∧ c G.rel G.w 2 = e ∧
       c G.rel G.w 3 = c A.rel A.w 3+q ∧
       ∀ j, 4 ≤ j → c G.rel G.w j = c A.rel A.w j := by
  let j := r-(A.size+helpers l q)
  let f := c A.rel A.w 2
  have hf : f ≤ A.size*A.size := by
    have b : f ≤ B A.size 2 := cap A.rel A.w 2
    have := tri A.size
    omega
  have bound := costStrip l q A.size f e s hl hls hs hw hf
  obtain ⟨sj,b⟩ := sides s e j hs ht hj
  have eq : A.size+(s+(j-s)+helpers l q)=r := by unfold j at *; omega
  obtain ⟨T,sz,ed,tr,none⟩ := tile s (j-s) l (e-(f+spokes l q)) q hl
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨A.join T,by rw [unionSize,sz,eq],?_,?_,?_⟩
  · rw [union,ed]
    change c A.rel A.w 2 + (e-(f+spokes l q)+spokes l q)=e
    unfold f at *
    omega
  · rw [union,tr]
  · intro j hj
    cases j with
    | zero => omega
    | succ k => rw [union,none _ hj,Nat.add_zero]

structure Fit (r e s l V Q : Nat) : Prop where
  pos : 0 < l
  digit : 2*l ≤ s
  lower : s*s ≤ e
  upper : e < (s+1)*(s+1)
  small : 4*(V+helpers l Q) ≤ s
  slack : 4*e ≤ (r-(V+helpers l Q))*(r-(V+helpers l Q))

theorem Fit.reduce {r e s l V Q v q : Nat} (h : Fit r e s l V Q)
    (hv : v ≤ V) (hq : q ≤ Q) : Fit r e s l v q := by
  have hh : v+helpers l q ≤ V+helpers l Q := by
    unfold helpers RowBounds.Digits.blocks
    apply Nat.add_le_add hv
    apply Nat.add_le_add_right
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos h.pos h.pos)).mpr
    exact Nat.le_trans (Nat.div_mul_le_self q _) hq
  have h' := Nat.sub_le_sub_left hh r
  exact ⟨h.pos,h.digit,h.lower,h.upper,
    Nat.le_trans (Nat.mul_le_mul_left 4 hh) h.small,
    Nat.le_trans h.slack (Nat.mul_le_mul h' h')⟩

theorem innerA {r e s l p n : Nat} {b h : Nat → Nat}
    (hi : Fits h b n 1 p) (tr : B (reserve h 1 p) 3 ≤ n)
    (fit : Fit r e s l (reserve h 1 p) (n+b 0)) :
    Inner r e p n b := by
  intro D hd
  obtain ⟨A,sz,counts⟩ := descend h b D n 1 p hi (fun i _ hi => hd i (by omega))
  have small := Nat.le_trans (cap A.rel A.w 3) (Nat.le_trans (mono sz _) tr)
  let q := n+D 0-c A.rel A.w 3
  have h0 := hd 0 (by omega)
  have ok := fit.reduce sz (show q ≤ n+b 0 by unfold q;omega)
  obtain ⟨G,szG,ed,t,higher⟩ := finish A r e s l q ok.pos ok.digit ok.lower ok.upper ok.small ok.slack
  refine ⟨G,szG,ed,?_⟩
  intro i hi
  by_cases i0 : i=0
  · subst i; unfold q at t; exact t.trans (Nat.add_sub_of_le (by omega))
  · rw [higher _ (by omega),counts _ (by omega) (by omega)]

end GP.Digits
