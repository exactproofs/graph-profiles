import Ends
import Rounding
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


/-- Label equal-sized lists so all entries of the second can be prescribed. -/
theorem matchLabels (w z : Word) (nd : w.Nodup) (len : w.length=z.length) :
    ∃ f : Nat → Nat, w.map f=z := by
  induction w generalizing z with
  | nil => exact ⟨id,by simp at len; exact (List.eq_nil_of_length_eq_zero len.symm).symm⟩
  | cons a w ih =>
    cases z with
    | nil => simp at len
    | cons b z =>
      obtain ⟨na,nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨f,h⟩ := ih z nd' (by simpa using len)
      let g := fun i => if i=a then b else f i
      have e : w.map g = w.map f := by
        apply List.map_congr_left
        intro i hi
        simp [g,show i≠a from fun eq => na (eq ▸ hi)]
      exact ⟨g,by rw [List.map_cons,e,h];simp [g]⟩

def pull (f : Nat → Nat) (R : Relation) : Relation where
  edge a b := R.edge (f a) (f b)
  irr a := R.irr (f a)
  sym a b := R.sym (f a) (f b)

/-- Move two sublists of size t in separate batches into the reserved positions. -/
theorem place {m t : Nat} (sm : 2*t ≤ m) (R : Relation) (x y : Word)
    (len : x.length+y.length=m) (tx : t ≤ x.length) (ty : t ≤ y.length)
    (j : Joined R x y) :
    ∃ S : Relation, Joined S (desc t) (segment t t) ∧
      (∀ k, c S (labels m t) k=c R (x++y) k) ∧
      (Independent R x → Independent S (desc t)) ∧ (Independent R y → Independent S (segment t t)) := by
  let z := x.drop t ++ y.drop t
  let Z := z ++ (x.take t ++ y.take t)
  have lenZ : (labels m t).length=Z.length := by
    simp [labels,Z,z];omega
  obtain ⟨f,hf⟩ := matchLabels _ _ ((ordered sm).symm.nodup (distinctDesc m)) lenZ
  have split {a b d e : Word} (eq : a++b=d++e) (len : a.length=d.length) : a=d ∧ b=e := by
    have l := congrArg (List.take a.length) eq
    have r := congrArg (List.drop a.length) eq
    rw [List.take_append_of_le_length (by omega : a.length ≤ a.length),
      List.take_append_of_le_length (by omega : a.length ≤ d.length),len] at l
    rw [List.drop_append_of_le_length (by omega : a.length ≤ a.length),
      List.drop_append_of_le_length (by omega : a.length ≤ d.length),len] at r
    have d1 : a.take d.length=a := by rw [← len];simp
    have d2 : a.drop d.length=[] := by rw [← len];simp
    simp [d1,d2] at l r
    exact ⟨l,r⟩
  unfold labels at hf
  unfold Z at hf
  rw [List.map_append,List.map_append] at hf
  have eq := (split hf (by simp [z];omega)).2
  obtain ⟨h1,h2⟩ := split eq (by simp;omega)
  have pp : (x++y).Perm Z := by
    have s1 : x.Perm (x.drop t ++ x.take t) := by
      have p := List.perm_append_comm (l₁:=x.take t) (l₂:=x.drop t)
      rw [List.take_append_drop] at p
      exact p
    have s2 : y.Perm (y.drop t ++ y.take t) := by
      have p := List.perm_append_comm (l₁:=y.take t) (l₂:=y.drop t)
      rw [List.take_append_drop] at p
      exact p
    apply (s1.append s2).trans
    unfold Z z
    rw [List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  refine ⟨pull f R,?_,?_,?_,?_⟩
  · intro i hi k hk
    have hi' : f i ∈ x.take t := by rw [← h1];exact List.mem_map.mpr ⟨i,hi,rfl⟩
    have hk' : f k ∈ y.take t := by rw [← h2];exact List.mem_map.mpr ⟨k,hk,rfl⟩
    exact j _ (List.take_subset _ _ hi') _ (List.take_subset _ _ hk')
  · intro k
    have g := relabel (pull f R) R f (fun _ _ => rfl) (labels m t) k
    rw [← g,perm R pp]
    exact congrArg (fun z => c R z k) (by simpa [labels,Z] using hf)

  · intro h i hi k hk
    have a (o : Nat) (ho : o∈desc t) : f o ∈ x.take t := by
      rw [← h1];exact List.mem_map.mpr ⟨o,ho,rfl⟩
    exact h _ (List.take_subset _ _ (a i hi)) _ (List.take_subset _ _ (a k hk))
  · intro h i hi k hk
    have a (o : Nat) (ho : o∈segment t t) : f o ∈ y.take t := by
      rw [← h2];exact List.mem_map.mpr ⟨o,ho,rfl⟩
    exact h _ (List.take_subset _ _ (a i hi)) _ (List.take_subset _ _ (a k hk))

def colours : Word → Word
 | [] => []
 | a::u => List.replicate a u.length ++ colours u

theorem colLength (u : Word) : (colours u).length = total id u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [colours,total,ih,Nat.add_comm]

theorem colSmall (u : Word) (i : Nat) (hi : i ∈ colours u) : i<u.length := by
  induction u with
  | nil => simp [colours] at hi
  | cons a u ih =>
    rw [colours] at hi
    rcases List.mem_append.mp hi with m|m
    · rw [(List.mem_replicate.mp m).2];simp
    · have := ih m;simp;omega

theorem colCount (u : Word) (k : Nat) : c (edges id) (colours u) k = elem u k := by
  induction u generalizing k with
  | nil => cases k <;> rfl
  | cons a u ih =>
    let v := List.replicate a u.length
    have ind : Independent (edges id) v := by
      intro i hi j hj
      rw [(List.mem_replicate.mp hi).2,(List.mem_replicate.mp hj).2]
      exact (edges id).irr _
    have adj : Joined (edges id) v (colours u) := by
      intro i hi j hj
      rw [(List.mem_replicate.mp hi).2]
      have h := colSmall u j hj
      simp [edges,h,show ¬u.length<j by omega]
    cases k with
    | zero => simp
    | succ k =>
      change c _ (v++colours u) _=_
      rw [linearCount ind adj,ih,ih,elemStep]
      simp [v]


theorem batch (u : Word) (t M : Nat) (sz : t ≤ total id u)
    (bound : ∀ a ∈ u, a ≤ M) :
    ∃ x y : Word, colours u = x++y ∧ Joined (edges id) x y ∧
        t ≤ x.length ∧ x.length ≤ t+M := by
  induction u generalizing t with
  | nil =>
    change t ≤ 0 at sz
    exact ⟨[],[],rfl,by simp [Joined],by simp;omega,by simp⟩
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
    · exact ⟨v,colours u,rfl,con,by omega,by omega⟩
    change t ≤ total id u + a at sz
    obtain ⟨x,y,eq,j,lo,hi⟩ := ih (t-a) (by omega) (fun b hb => bound b (by simp [hb]))
    refine ⟨v++x,y,?_,?_,by rw [List.length_append];omega,by rw [List.length_append];omega⟩
    · rw [colours,eq,List.append_assoc]
    · intro i h1 k h2
      rcases List.mem_append.mp h1 with h1|h1
      · exact con i h1 k (by rw [eq];simp [h2])
      · exact j i h1 k h2

theorem roundedCore (m t : Nat) (u : Word) (sz : total id u=m)
    (sm : 2*t ≤ m) (bound : ∀ a ∈ u, a+2*t ≤ m) :
    ∃ R : Relation, Joined R (desc t) (segment t t) ∧
        c R (labels m t) 2=elem u 2 ∧ c R (labels m t) 3=elem u 3 := by
  obtain ⟨x,y,eq,j,lo,hi⟩ := batch u t (m-2*t) (by omega)
    (fun a ha => by have := bound a ha;omega)
  have length := colLength u
  rw [eq,List.length_append,sz] at length
  obtain ⟨R,j',cl,_⟩ := place sm _ x y length lo (by omega) j
  rw [← eq] at cl
  exact ⟨R,j',(cl 2).trans (colCount u _),(cl 3).trans (colCount u _)⟩

end GP.Digits
