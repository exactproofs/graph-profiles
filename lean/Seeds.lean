import OrderTargets
import FiniteBridge
namespace GP.Minimum
open GP.Window GP.Marked GP.Rows
set_option maxHeartbeats 2600000
def graph (k m : ℕ) : Graph where
  rel := {
    edge := fun x y => if x = y then false else m.testBit (6*min x y + max x y)
    sym := fun a b => by simp [min_comm a b,max_comm a b,eq_comm]
    irr := fun a => by simp }
  w := List.range k
def stamp (G : Graph) := ((dist G).map fun a => 10^a.1).sum
def Seed (q T k : ℕ) := ∃ g : Fin (T+1) → Graph,
  (∀ i, (g i).size = k ∧ book q i (g i)) ∧ (∀ i j, same (g i) (g j)) ∧
  ∀ i j, stamp (g i) = stamp (g j) → i = j

theorem seed {q T k : ℕ} (g : Fin (T+1) → Graph) (s : Fin (T+1) → Finset ℕ)
    (len : k ≤ 6)
    (a : ∀ i, (g i).size = k ∧ (s i).card = q ∧ (∀ x ∈ s i, (g i).w.count x = 1) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → (g i).rel.edge x y = true) ∧
      (common (g i) (s i)).card = i.val ∧
      (∀ x ∈ common (g i) (s i), (g i).w.count x = 1) ∧
      ∀ x ∈ common (g i) (s i), ∀ y ∈ common (g i) (s i), (g i).rel.edge x y = false)
    (b : ∀ i, ∀ j : Fin 7, clique (g i) j = clique (g 0) j)
    (e : ∀ i j, stamp (g i) = stamp (g j) → i = j) : Seed q T k := by
  refine ⟨g,fun i => ⟨(a i).1,s i,(a i).2⟩,?_,e⟩
  intro i j l
  by_cases h : l < 7
  · exact (b i ⟨l,h⟩).trans (b j ⟨l,h⟩).symm
  have zh (t) : c (g t).rel (g t).w l = 0 := by
    have sz := (a t).1
    unfold Graph.size at sz
    exact Nat.eq_zero_of_le_zero ((cap _ _ _).trans_eq (small (by omega)))
  exact (zh i).trans (zh j).symm

theorem liftSeed {q T k n d r : ℕ} (hr : 0<r) (hq : q ≤ r) (hd : 1 ≤ d)
    (s : Seed q T k) (hn : k+(r-q) ≤ n) :
    M (n-(k+(r-q))) d ≤ (spectrum (window r T) n d).card := by
  obtain ⟨f,a,sameF,inj⟩ := s
  let ix := fun t => (⟨min t T,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (T+1))
  let b := fun t => tall (r-q) (f (ix t))
  have sz (t) : (b t).size = k+(r-q) := (tallSize ..).trans (by rw [(a _).1])
  rw [←sz 0] at hn ⊢
  apply (bounds _ hn hd ?_).1
  intro A
  refine ⟨fun t => (b t).join A,?_,?_⟩
  · intro t ht
    refine ⟨by rw [unionSize,unionSize,sz t,sz 0],?_,joinBook hr ?_ A⟩
    · rintro (_|j)
      · rfl
      rw [GP.Rows.union,GP.Rows.union,tallSame (sameF (ix t) (ix 0)) (r-q) (j+1)]
    have aux (l : ℕ) : book (q+l) (ix t) (tall l (f (ix t))) := by
      induction l with
      | zero => exact (a _).2
      | succ _ ih => exact coneBook ih
    simpa only [b,ix,min_eq_left ht,Nat.add_sub_of_le hq] using aux (r-q)
  intro t ht u hu e
  have p := descend (sameF (ix t) (ix u)) (r-q) (cancel e)
  have he := inj _ _ (show stamp (f (ix t)) = stamp (f (ix u)) from
    (p.map (fun x : ℕ × ℕ => (10 : ℕ)^x.1)).sum_eq)
  simpa only [ix,min_eq_left ht,min_eq_left hu] using congrArg Fin.val he
end GP.Minimum
