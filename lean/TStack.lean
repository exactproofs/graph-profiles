import Short
namespace GP.Digits.Tall
open GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


inductive Stack (R : Relation) (t : Nat) : Nat → Word → Prop
 | empty : Stack R t 0 []
 | more {j : Nat} {u v : Word} :
     u.length=t → Joined R u v → Stack R t j v → Stack R t (j+1) (u++v)

def preQ (t a : Nat) : Nat → Word → Word
  | 0,_ => []
  | k+1,q => (q.take t).take a ++ preQ t a k (q.drop t)

theorem subPreQ (t a k : Nat) (q : Word) : (preQ t a k q).Sublist q := by
  induction k generalizing q with
  | zero => simp [preQ]
  | succ k ih =>
    rw [preQ]
    have := (List.take_sublist a (q.take t)).append (ih (q.drop t))
    rwa [List.take_append_drop] at this

namespace Stack
variable {R S T : Relation} {t a k : Nat} {q : Word}

theorem len (h : Stack R t k q) : q.length=k*t := by
  induction h with
  | empty => simp
  | more l _ _ ih => rw [List.length_append,l,ih,Nat.succ_mul,Nat.add_comm]

theorem groups (h : Stack R t k q) : Groups R t k q := by
  induction h with
  | empty => exact .empty
  | more l j _ ih => exact .more (Nat.le_of_eq l.symm) j ih

theorem take (h : Stack R t k q) (l : a≤t) : Stack R a k (preQ t a k q) := by
  induction h with
  | empty => exact .empty
  | @more k u v le j h ih =>
    rw [preQ,List.take_append_of_le_length (Nat.le_of_eq le.symm),
      List.drop_append_of_le_length (Nat.le_of_eq le.symm),←le,List.take_length,List.drop_length,List.nil_append,le]
    exact .more (by simp [le,Nat.min_eq_left l]) (fun i hi y hy =>
      j i (List.take_subset _ _ hi) y ((subPreQ _ _ _ _).subset hy)) ih

theorem consInv {u v : Word} (h : Stack R t (k+1) (u++v)) (l : u.length=t) :
    Joined R u v ∧ Stack R t k v := by
  generalize eq : u++v=w at h
  cases h with
  | @more _ x y len j h =>
    have u1 : u=x := by
      have e := congrArg (List.take t) eq
      rw [List.take_append_of_le_length (by omega : t≤u.length),
          List.take_append_of_le_length (by omega : t≤x.length),←l,List.take_length,l,←len,List.take_length] at e
      exact e
    subst x
    have u2 := List.append_cancel_left eq
    subst y
    exact ⟨j,h⟩

theorem lift (p : Stack R t k q) (h : ∀ i∈q, ∀ j∈q, R.edge i j=true → S.edge i j=true) :
    Stack S t k q := by
  induction p with
  | empty => exact .empty
  | more l c _ ih =>
    exact .more l (fun i hi j hj => h i (by simp [hi]) j (by simp [hj]) (c _ hi _ hj))
      (ih (fun i hi j hj => h _ (by simp [hi]) _ (by simp [hj])))

theorem cut (p : Stack R t k q) (z : Stack T t k q)
    (h : ∀ i j, R.edge i j=true → T.edge i j=true → S.edge i j=true) : Stack S t k q := by
  induction p with
  | empty => exact .empty
  | more l c _ ih =>
    obtain ⟨a,b⟩ := z.consInv l
    exact .more l (fun i hi j hj => h i j (c i hi j hj) (a i hi j hj)) (ih b)

theorem complete (size : q.length=k*t) (full : ∀ i∈q, ∀ j∈q, i≠j → R.edge i j=true)
    (nd : q.Nodup) : Stack R t k q := by
  induction k generalizing q with
  | zero => rw [Nat.zero_mul] at size;rw [List.eq_nil_of_length_eq_zero size];exact .empty
  | succ k ih =>
    rw [Nat.succ_mul] at size
    have a := List.take_append_drop t q
    have l : (q.take t).length=t := by simp [Nat.min_eq_left (show t≤q.length by omega)]
    have b : (q.take t++q.drop t).Nodup := by rwa [a]
    rw [←a]
    apply Stack.more l
    · intro i hi j hj
      apply full _ (List.take_subset _ _ hi) _ (List.drop_subset _ _ hj)
      rintro rfl
      exact Layout.apart b hi hj
    exact ih (by simp;omega) (fun i hi j hj => full _ (List.drop_subset _ _ hi) _
      (List.drop_subset _ _ hj)) (nd.sublist (List.drop_sublist _ _))

theorem pullback {v : Word} {f : Nat → Nat} (h : Stack R t k q) (e : v.map f=q) :
    Stack (pull f R) t k v := by
  induction h generalizing v with
  | empty => simp at e;subst v;exact .empty
  | @more k x y len j _ ih =>
    have a : (v.take t).map f=x := by
      rw [List.map_take,e,List.take_append_of_le_length (Nat.le_of_eq len.symm),←len,List.take_length]
    have b : (v.drop t).map f=y := by
      rw [List.map_drop,e,List.drop_append_of_le_length (Nat.le_of_eq len.symm),←len,List.drop_length,List.nil_append]
    rw [← List.take_append_drop t v]
    refine .more (by rw [←List.length_map (f:=f),a,len]) ?_ (ih b)
    intro i hi l hl
    exact j (f i) (a ▸ List.mem_map.mpr ⟨i,hi,rfl⟩) (f l) (b ▸ List.mem_map.mpr ⟨l,hl,rfl⟩)

end Stack
end GP.Digits.Tall
