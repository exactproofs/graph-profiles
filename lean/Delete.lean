import Parts
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


theorem sqCap (v : Word) (a : Nat) (h : ∀ i∈v, i ≤ a) : sq v ≤ a*total id v := by
  induction v with
  | nil => simp [sq,total]
  | cons x v ih =>
    have sm := ih (fun i hi => h i (by simp [hi]))
    change sq v+x*x ≤ a*(total id v+x)
    rw [Nat.mul_add]
    exact Nat.add_le_add sm (Nat.mul_le_mul_right x (h x (by simp)))

theorem deletePrice (v : Word) (a : Nat) (h : ∀ i∈v, i ≤ a) :
    16*((a+total id v)*total id v) ≤ 16*elem v 2+9*((a+total id v)*(a+total id v)) := by
  have cap := sqCap v a h
  have eq := squares v
  have am := squareAM (3*a) (total id v)
  rw [Nat.mul_assoc 3 a,show 3*a*(3*a)=3*3*(a*a) by ac_rfl] at am
  rw [squared,Nat.add_mul a (total id v)]
  omega

theorem elemPerm {u v : Word} (h : u.Perm v) (j : Nat) : elem u j=elem v j := by
  induction h generalizing j with
  | nil => rfl
  | cons x _ ih =>
    cases j with
    | zero => simp
    | succ j => rw [elemStep,elemStep,ih,ih]
  | swap x y l =>
    match j with
    | 0 => simp
    | 1 => simp [elemStep];omega
    | j+2 =>
      simp only [elemStep,Nat.mul_add,← Nat.mul_assoc]
      rw [Nat.mul_comm x y]
      omega
  | trans _ _ ih ih' => exact (ih _).trans (ih' _)

theorem largest (u : Word) (pos : 0<total id u) :
    ∃ a v, u.Perm (a::v) ∧ 0<a ∧ ∀ x∈v, x≤a := by
  induction u with
  | nil => simp [total] at pos
  | cons a u ih =>
    by_cases h : 0<total id u
    · obtain ⟨b,v,p,pb,mx⟩ := ih h
      by_cases cmp : a ≤ b
      · refine ⟨b,a::v,(p.cons _).trans (.swap _ _ _),pb,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with h|h
        · omega
        · exact mx x h
      · refine ⟨a,b::v,p.cons _,by omega,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with h|h
        · omega
        · have := mx x h;omega
    · change 0<total id u+a at pos
      refine ⟨a,u,.refl _,by omega,?_⟩
      intro i hi
      have hh (w : Word) (x : Nat) (mem : x∈w) : x ≤ total id w := by
        induction w with
        | nil => simp at mem
        | cons z w ih =>
          change x ≤ total id w + z
          rcases List.mem_cons.mp mem with e|e
          · omega
          · have := ih e;omega
      have := hh u i hi;omega

/-- At each step delete a vertex from a largest part, then recompute
    the largest part. Here m is the order after all k deletions. -/
theorem prune (k m n A : Nat) (u : Word) (size : total id u=m+k)
    (le : m+k ≤ n) (bound : ∀ x∈u, x ≤ A) :
    ∃ v : Word, total id v=m ∧ (∀ x∈v, x ≤ A) ∧
      elem v 2+k*(m-A) ≤ elem u 2 ∧
      16*(elem v 3 + m*elem u 2) ≤ 16*(elem u 3 + m*elem v 2)+k*(9*(n*n)) := by
  induction k generalizing u with
  | zero => exact ⟨u,by omega,bound,by omega,by omega⟩
  | succ k ih =>
    obtain ⟨a,w,p,pa,mx⟩ := largest u (by omega)
    have bd : a ≤ A := bound a (p.mem_iff.mpr (by simp))
    have s := elemPerm p 1
    rw [first,first] at s
    change total id u=total id w+a at s
    let u' := (a-1)::w
    have sz : total id u'=m+k := by change total id w+(a-1)=_;omega
    have b : ∀ x∈u', x ≤ A := by
      intro x hx
      rcases List.mem_cons.mp hx with e|e
      · omega
      · have := mx x e;omega
    obtain ⟨v,sv,bv,hv,price⟩ := ih u' sz (by omega) b
    have reduce (j : Nat) : elem u (j+1) = elem u' (j+1)+elem w j := by
      rw [elemPerm p,elemStep]
      unfold u'
      rw [elemStep,Nat.add_assoc,← Nat.succ_mul,show (a-1).succ=a by omega]
    have edge : elem u 2=elem u' 2+total id w := by simpa [first] using reduce 1
    have tri : elem u 3=elem u' 3+elem w 2 := reduce 2
    have cap := deletePrice w a mx
    have h1 := Nat.mul_le_mul_right (total id w) (show m ≤ a+total id w by omega)
    have h2 := Nat.mul_le_mul (show a+total id w ≤ n by omega) (show a+total id w ≤ n by omega)
    refine ⟨v,sv,bv,?_,?_⟩
    · rw [Nat.succ_mul k];omega
    · rw [Nat.succ_mul k,edge,Nat.mul_add m]
      omega

end GP.Digits
