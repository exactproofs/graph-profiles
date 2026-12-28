import TTower
namespace GP.Digits.Tall
open GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


theorem gatherSmall (t k : Nat) (v : Word) (sz : k*(2*t)≤total id v) (cap : ∀ a∈v,a≤t) :
    ∃ q, q.Sublist (colours v) ∧ Stack (edges id) t k q := by
  induction k generalizing v with
  | zero => exact ⟨[],by simp,.empty⟩
  | succ k ih =>
    rw [Nat.succ_mul] at sz
    obtain ⟨x,y,h,j,lo,hi,sub⟩ := divide v t t (by omega) cap
    have eq := colLength v
    rw [h,List.length_append,colLength] at eq
    obtain ⟨q,s,g⟩ := ih y (by omega) (fun a ha => cap _ (sub.subset ha))
    rw [h]
    exact ⟨_,(List.take_sublist t x).append s,.more (by simp [Nat.min_eq_left lo])
      (fun i hi l hl => j i (List.take_subset _ _ hi) l (s.subset hl)) g⟩

theorem gatherLarge (t k : Nat) (v : Word) (sz : k≤v.length) (cap : ∀ a∈v,t≤a) :
    ∃ q, q.Sublist (colours v) ∧ Stack (edges id) t k q := by
  induction k generalizing v with
  | zero => exact ⟨[],by simp,.empty⟩
  | succ k ih =>
    cases v with
    | nil => simp at sz
    | cons a v =>
      obtain ⟨q,s,g⟩ := ih v (by simp at sz;omega) (fun z hz => cap _ (by simp [hz]))
      have l := cap a (by simp)
      have sub := (List.take_sublist t (List.replicate a v.length)).append s
      refine ⟨_,sub,.more (by simp [Nat.min_eq_left l]) ?_ g⟩
      intro i hi y hy
      rw [(List.mem_replicate.mp (List.take_subset _ _ hi)).2]
      have h := colSmall v y (s.subset hy)
      simp [edges,h,show ¬ v.length<y by omega]

theorem gather {n i a b k W : Nat} {u : Word} (sz : Size n k W)
    (s : Stage n i a b u) (ki : k≤ i) :
    ∃ x q, (x++q).Sublist (colours (b::a::u)) ∧ x.length=tall k W ∧
      Joined (edges id) x q ∧ Stack (edges id) (tall k W) k q := by
  let t := tall k W
  have g : ∃ q, q.Sublist (colours (b::a::u)) ∧ Stack (edges id) t (k+1) q := by
    by_cases h : t≤a
    · obtain ⟨q,sub,f⟩ := gatherLarge t (k+1) (a::u) (by simp [s.len,ki]) (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|e
        · exact h
        exact Nat.le_trans h (s.bal z e).1)
      exact ⟨_,sub.trans (List.sublist_append_right _ _),f⟩
    have m := sz.small
    unfold bar at m
    apply gatherSmall
    · have eq : total id (b::a::u)=n := by
        change total id u+a+b=n
        have := s.sz;omega
      rw [eq,Nat.mul_left_comm (k+1) 2, Nat.succ_mul k t]
      unfold t
      rw [show (k+2)*tall k W=k*tall k W+2*tall k W by rw [Nat.add_mul]] at m
      omega
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|rfl|e
    · have := s.last;omega
    · omega
    have := s.bal z e;omega
  obtain ⟨q,sub,h⟩ := g
  cases h with
  | more l j st => exact ⟨_,_,sub,l,j,st⟩

end GP.Digits.Tall
