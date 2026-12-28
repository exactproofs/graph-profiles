import Transfer
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem compressed (R : Relation) (s : Stock) : sat R (expand s) := by
  suffices general : ∀ i, ∀ t : Stock, t.length≤i → sat R (expand t) from
    general _ s (Nat.le_refl _)
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro t len
    rcases separated R t with ⟨u,n,w⟩|⟨x,y,a,b,v,p,off⟩
    · unfold sat;rw [n,w,w]
      intro d h k f dp lo hi p q
      obtain ⟨j,l,r⟩ := inventory u lo hi
      exact closeMass dp lo hi p q l r
    have ep := expandP p
    unfold sat
    rw [ep.length_eq,perm R ep,perm R ep]
    have l := p.length_eq
    simp only [List.length_cons] at l
    exact pairReduce R off a b v (ih (v.length+1) (by omega))

theorem envelope (R : Relation) (w : Word) :
    Bound w.length (c R w 2) (c R w 3) := by
  let s := w.map fun x => (x,1)
  have sw : expand s=w := by
    unfold s
    induction w with
    | nil => rfl
    | cons x w ih => simp [expand,ih]
  have z := compressed R s
  rw [sw] at z
  exact z

theorem rowEnvelope {n e q : Nat} (h : Row n e 3 q) : Bound n e q := by
  obtain ⟨G,sz,rfl,rfl⟩ := h
  rw [←sz]
  exact envelope G.rel G.w

end GP.Tri
