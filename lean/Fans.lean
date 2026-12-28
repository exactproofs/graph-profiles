import GraphCounts
import RowArithmetic
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000

variable {R : Relation} {w : Word}

/-- Independent new vertices, each with a triangle-free link. -/
inductive Fans (R : Relation) (w : Word) : Nat → Nat → Nat → Prop
 | nil : Fans R w 0 0 0
 | add {h e v : Nat} {u : Word} : Available w u → (∀ j, 3 ≤ j → c R u j = 0) →
     Fans R w h e v → Fans R w (h+1) (e+u.length) (v+c R u 2)

/-- Simultaneous version of Rows.Helpers.build, retaining all higher counts. -/
theorem Fans.build {h e v : Nat} (a : Fans R w h e v) :
    ∃ (S : Relation) (p : Word), p.length = h ∧ (∀ x ∈ p, x ∉ w) ∧ Agrees S R w ∧
      c S (p++w) 2 = c R w 2 + e ∧ c S (p++w) 3 = c R w 3 + v ∧
      ∀ j, 4 ≤ j → c S (p++w) j = c R w j := by
  induction a with
  | nil => exact ⟨R,[],rfl,by simp,fun _ _ _ _ => rfl,rfl,rfl,by intros; rfl⟩
  | @add h e v u hu flat _ ih =>
    obtain ⟨S,p,sz,dis,keep,edgesOld,countOld,higher⟩ := ih
    obtain ⟨f,pf⟩ := hu
    let x := fresh (p++w)
    let g := fun y => if y ∈ w then f y else false
    let T := cone S x g
    have away : x ∉ p++w := outside _
    have diff (y : Nat) (hy : y ∈ p++w) : y ≠ x := fun h => away (h ▸ hy)
    have untouched : Agrees T S (p++w) := by
      intro i hi j hj
      simp [T,cone,diff i hi,diff j hj]
    have onW : Agrees T R w := by
      intro i hi j hj
      exact (untouched i (by simp [hi]) j (by simp [hj])).trans (keep i hi j hj)
    have fp : p.filter (T.edge x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      simp [T,cone,g,dis y hy]
    have fw : w.filter (T.edge x) = w.filter f := by
      apply List.filter_congr
      intro y hy
      simp [T,cone,g,hy,diff y (by simp [hy])]
    have neigh : (p++w).filter (T.edge x) = w.filter f := by rw [List.filter_append,fp,fw,List.nil_append]
    have cn (j : Nat) : c T (w.filter f) j = c R u j := by
      have sub : Agrees T R (w.filter f) :=
        fun i hi j hj => onW i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1
      rw [same sub, perm R pf]
    refine ⟨T,x::p,by simp [sz],?_,onW,?_,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · intro m
        exact away (List.mem_append.mpr (Or.inr m))
      · exact dis y m
    · rw [List.cons_append,edgeCons,same untouched,edgesOld,neigh,pf.length_eq,Nat.add_assoc]
    · rw [List.cons_append,cons,same untouched,countOld,neigh,cn,Nat.add_assoc]
    · intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [List.cons_append,cons,same untouched,higher _ hj,neigh,cn,flat _ (by omega),Nat.add_zero]


def segment (x : Nat) : Nat → Word
 | 0 => []
 | j+1 => (x+j)::segment x j

@[simp] theorem segLen (x y : Nat) : (segment x y).length=y := by
  induction y <;> simp_all [segment]

theorem segMem (x y i : Nat) : i ∈ segment x y ↔ x ≤ i ∧ i<x+y := by
  induction y with
  | zero => simp [segment]
  | succ y ih => rw [segment,List.mem_cons,ih]; omega

theorem descMem (a i : Nat) : i ∈ desc a ↔ i<a := by
  induction a with
  | zero => simp [desc]
  | succ a ih => rw [desc,List.mem_cons,ih]; omega

theorem select (x y a b : Nat) (ha : a ≤ x) (hb : b ≤ y) :
    Available (desc (x+y)) (segment x b ++ desc a) := by
  let f := fun i : Nat => decide (i < a ∨ (x ≤ i ∧ i < x+b))
  have base : (desc x).filter f = desc a := by
    have hg : (desc x).filter f = (desc x).filter ((edges (fun _ => a)).edge x) := by
      apply List.filter_congr
      intro i hi
      have l := (descMem _ _).mp hi
      simp [edges,f,l,show ¬ x < i by omega,show ¬ x ≤ i by omega]
    rw [hg,cut _ _ _ (by omega),Nat.min_eq_right ha]
  have he (j : Nat) : (desc (x+j)).filter f = segment x (min j b) ++ desc a := by
    induction j with
    | zero => simpa [segment] using base
    | succ j ih =>
      rw [← Nat.add_assoc,desc,List.filter_cons,ih]
      by_cases h : j < b
      · rw [if_pos (by simp [f];omega),Nat.min_eq_left (by omega),
          Nat.min_eq_left (by omega),segment,List.cons_append]
      · rw [if_neg (by simp [f];omega),Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
  exact ⟨f,by rw [he,Nat.min_eq_right hb]⟩

end GP.Digits
