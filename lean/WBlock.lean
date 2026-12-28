import WCone
namespace GP.Window
open GP.Rows GP.Marked
set_option maxHeartbeats 1500000
def blank (n : ℕ) : Graph := ⟨Graph.empty.rel,List.range n⟩
def star (t : ℕ) := cone (blank t)
def base (t b : ℕ) := (star t).join (cone ((star 1).join (blank b)))
def block (r T t : ℕ) := tall (r-1) (base t (T-t))

@[simp] theorem blankSize (n : ℕ) : (blank n).size = n := by simp [blank,Graph.size]
theorem blankZero (n j : ℕ) : c (blank n).rel (blank n).w (j+2) = 0 :=
  independentZero (fun _ _ _ _ => rfl) (by omega)
theorem blankBook (n : ℕ) : book 0 n (blank n) := by
  have eq : common (blank n) ∅ = (List.range n).toFinset := by simp [common,blank]
  refine ⟨∅,rfl,by simp,by simp,by rw [eq,List.toFinset_card_of_nodup (List.nodup_range n),
    List.length_range],?_,fun _ _ _ _ => rfl⟩
  rw [eq]
  exact fun _ h => List.count_eq_one_of_mem (List.nodup_range n) (List.mem_toFinset.mp h)

theorem baseSize (t b : ℕ) : (base t b).size = t+b+4 := by
  simp only [base,star,unionSize,coneSize,blankSize]
  omega

theorem blockSize {r : ℕ} (hr : 0<r) {t T : ℕ} (ht : t≤T) :
    (block r T t).size = r+T+3 := by rw [block,tallSize,baseSize]; omega

theorem blockBook {r : ℕ} (hr : 0<r) (T t : ℕ) : book r t (block r T t) := by
  have a : ∀ j, book (j+1) t (tall j (base t (T-t))) := by
    intro j
    induction j with
    | zero => exact joinBook (by decide : 0<1) (coneBook (blankBook t)) _
    | succ j ih => exact coneBook ih
  simpa only [Nat.sub_add_cancel hr] using
    (show book (r-1+1) t (block r T t) from a (r-1))

theorem starEdges (t : ℕ) : c (star t).rel (star t).w 2 = t := by
  rw [star,coneC,blankZero,c1,Nat.zero_add]
  exact blankSize t
theorem starZero (t j : ℕ) : c (star t).rel (star t).w (j+3) = 0 := by
  rw [star,coneC,blankZero,blankZero]

theorem baseEdges (t b : ℕ) : c (base t b).rel (base t b).w 2 = t+b+3 := by
  rw [base,GP.Rows.union,starEdges,coneC,GP.Rows.union,starEdges,blankZero,c1]
  have e := unionSize (star 1) (blank b)
  rw [star,coneSize,blankSize,blankSize] at e
  change _ + (_ + ((star 1).join (blank b)).size) = _
  rw [show ((star 1).join (blank b)).size = 1+1+b from e]
  omega

theorem baseSame (T : ℕ) {t : ℕ} (ht : t≤T) : same (base t (T-t)) (base 0 (T-0)) := by
  rintro (_|_|_|j)
  · rfl
  · rw [c1,c1]
    change (base _ _).size = (base _ _).size
    rw [baseSize,baseSize]; omega
  · rw [baseEdges,baseEdges]; omega
  simp only [base,GP.Rows.union,starZero,coneC,blankZero]

def weight (p : ℕ × ℕ) := if p.2 = 0 then 0 else p.1
theorem score (t b : ℕ) : ((dist (base t b)).map weight).sum = b+6 := by
  have e (k : ℕ) : (dist (blank k)).map (weight ∘ bump) = (List.range k).map (fun _ => 0) := by
    simp [dist,blank,localPair,Graph.empty,Function.comp_def,weight,bump]
  have z (l : Word) : (l.map (fun _ => (0:ℕ))).sum = 0 := by induction l <;> simp_all
  rw [base,distAdd,List.map_append,List.sum_append,coneHist,distAdd,GP.Rows.union,
    starEdges,blankZero,unionSize,blankSize]
  have h : (star 1).size = 2 := by rw [star,coneSize,blankSize]
  rw [h,show dist (star 1) = [(1,0),(1,0)] by rfl,star,coneHist,blankSize,blankZero]
  simp only [List.map_cons,List.map_append,List.map_map,e,List.sum_cons,List.sum_append,z]
  simp [weight,bump]
  omega

theorem distinguish {r T t u : ℕ} (ht : t≤T) (hu : u≤T) (A : Graph)
    (iso : ((block r T t).join A).Iso ((block r T u).join A)) : t = u := by
  have s : same (base t (T-t)) (base u (T-u)) :=
    fun j => (baseSame T ht j).trans (baseSame T hu j).symm
  have val := ((descend s (r-1) (cancel iso)).map weight).sum_eq
  rw [score,score] at val
  omega

/-- The order and all positive clique counts are fixed for the entire family.
Isomorphism compares full adjacency tables after permutation of positions. -/
def window (r T : ℕ) (G : Graph) : Prop :=
  ∃ g : ℕ → Graph, (∀ t ≤ T, (g t).size = G.size ∧ same (g t) G ∧ book r t (g t)) ∧
    ∀ t ≤ T, ∀ u ≤ T, (g t).Iso (g u) → t = u

theorem lower {r T n d : ℕ} (hr : 0<r) (hd : 1≤d) (hn : r+T+3≤n) :
    M (n-(r+T+3)) d ≤ (spectrum (window r T) n d).card := by
  have h := blockSize hr (Nat.zero_le T)
  rw [←h] at hn ⊢
  apply (bounds _ hn hd ?_).1
  intro A
  refine ⟨fun t => (block r T t).join A,?_,fun _ ht _ hu => distinguish ht hu A⟩
  intro t ht
  refine ⟨by rw [unionSize,unionSize,blockSize hr ht,h],?_,joinBook hr (blockBook hr T t) A⟩
  rintro (_|k)
  · rfl
  rw [GP.Rows.union,GP.Rows.union,block,block,tallSame (baseSame T ht) (r-1) (k+1)]
end GP.Window
