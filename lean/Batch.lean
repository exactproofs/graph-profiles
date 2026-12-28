import Peak
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem divide (u : Word) (t M : Nat) (sz : t ≤ total id u)
    (bound : ∀ a ∈ u, a ≤ M) :
    ∃ x y : Word, colours u = x++colours y ∧ Joined (edges id) x (colours y) ∧
        t ≤ x.length ∧ x.length ≤ t+M ∧ y.Sublist u := by
  induction u generalizing t with
  | nil =>
    change t ≤ 0 at sz
    exact ⟨[],[],rfl,by simp [Joined],by simp;omega,by simp,by simp⟩
  | cons a u ih =>
    have h := bound a (by simp)
    let v := List.replicate a u.length
    have le : v.length = a := List.length_replicate ..
    have con : Joined (edges id) v (colours u) := by
      intro i hi j hj
      rw [(List.mem_replicate.mp hi).2]
      have h := colSmall u j hj
      simp [edges,h,show ¬u.length<j by omega]
    by_cases small : t ≤ a
    · exact ⟨v,u,rfl,con,by omega,by omega,by simp⟩
    change t ≤ total id u + a at sz
    obtain ⟨x,y,eq,j,lo,hi,sub⟩ := ih (t-a) (by omega) (fun b hb => bound b (by simp [hb]))
    refine ⟨v++x,y,?_,?_,by rw [List.length_append];omega,by rw [List.length_append];omega,sub.cons _⟩
    · rw [colours,eq,List.append_assoc]
    · intro i h1 k h2
      rcases List.mem_append.mp h1 with h1|h1
      · exact con i h1 k (by rw [eq];simp [h2])
      · exact j i h1 k h2


theorem atLeast (a : Nat) (u : Word) (h : ∀ x∈u, a≤x) :
    u.length*a ≤ total id u := by
  induction u with
  | nil => simp [total]
  | cons x u ih =>
    have t := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    rw [List.length_cons,Nat.succ_mul]
    change _ ≤ total id u+x
    omega

theorem batches {n i a b k W : Nat} {u : Word} (sz : Measure n k W)
    (s : Stage n i a b u) (ki : k ≤ i) :
    ∃ x y z : Word, colours (a::b::u) = x++(y++z) ∧
      Joined (edges id) x (y++z) ∧ Joined (edges id) y z ∧
      side W ≤ x.length ∧ side W ≤ y.length ∧ remPart k (side W) ≤ z.length := by
  have ap := atLeast a u (fun x hx => (s.bal x hx).1)
  rw [s.len] at ap
  have := s.sz
  have ka := Nat.mul_le_mul_right a ki
  have cap : ∀ x∈a::b::u, x ≤ a+1 := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with e|e|e
    · omega
    · have := s.last;omega
    · exact (s.bal x e).2
  have small := sz.small
  have pos := sidePos sz.large
  have len := colLength (a::b::u)
  rw [s.mass] at len
  obtain ⟨x,v,eq,j,l,h,sub⟩ := divide _ (side W) (a+1) (by rw [s.mass];omega) cap
  rw [eq,List.length_append,colLength] at len
  rcases sz.order with rfl|rfl
  · exact ⟨x,colours v,[],by simpa using eq,by simpa using j,by simp [Joined],
        l,by rw [colLength];omega,Nat.le_refl _⟩
  · obtain ⟨y,z,eq',j',l',h'⟩ := batch v (side W) (a+1) (by omega)
      (fun r hr => cap _ (sub.subset hr))
    have capz := colLength v
    rw [eq',List.length_append] at capz
    rw [eq'] at eq j
    exact ⟨x,y,z,eq,j,j',l,l',by change side W ≤ _;omega⟩

theorem detach {u w : Word} (s : u.Sublist w) :
    ∃ v, w.Perm (v++u) := by
  induction s with
  | slnil => exact ⟨[],List.Perm.refl _⟩
  | @cons l₁ l₂ x h ih =>
    obtain ⟨v,p⟩ := ih
    exact ⟨x::v,List.Perm.cons _ p⟩
  | @cons₂ l₁ l₂ x h ih =>
    obtain ⟨v,p⟩ := ih
    exact ⟨v,(List.Perm.cons x p).trans (List.perm_middle.symm)⟩

theorem headCost (R : Relation) (u v : Word) (n : Nat) (hn : (u++v).length≤n) :
    c R (u++v) 2 ≤ c R v 2 + u.length*n := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.cons_append,List.length_cons] at hn
    have := ih (by omega)
    rw [List.cons_append,edgeCons,List.length_cons,Nat.succ_mul]
    have := List.length_filter_le (R.edge x) (u++v)
    omega

end GP.Digits.Next
