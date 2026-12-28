import Edit
import RowArithmetic
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


variable {R S T : Relation} {w u v : Word} {x y t : Nat}

theorem canSelect (nd : w.Nodup) (su : u.Sublist w) : Available w u := by
  let f := fun x : Nat => decide (x∈u)
  have he : w.filter f = u := by
    unfold f
    clear f
    induction su with
    | slnil => rfl
    | @cons l₁ l₂ a h ih =>
      have nh : a∉l₁ := fun ha => (List.nodup_cons.mp nd).1 (h.subset ha)
      rw [List.filter_cons,if_neg (by simp [nh])]
      exact ih (List.nodup_cons.mp nd).2
    | @cons₂ l₁ l₂ a h ih =>
      have eq : l₂.filter (fun x => decide (x∈a::l₁)) =
          l₂.filter (fun x => decide (x∈l₁)) := by
        apply List.filter_congr
        intro z hz
        have nz : z≠a := fun e => (List.nodup_cons.mp nd).1 (e ▸ hz)
        simp [nz]
      rw [List.filter_cons,if_pos (by simp),eq,ih (List.nodup_cons.mp nd).2]
  exact ⟨f,by rw [he]⟩

structure Labels (w u v : Word) (t : Nat) : Prop where
  nd : w.Nodup
  sub : (u++v).Sublist w
  lu : u.length=t
  lv : v.length=t
  pos : 1 ≤ t

def Allowed (R : Relation) (u v : Word) := Independent R u ∧ Joined R u v

def baseline3 (R : Relation) (w v : Word) := c R w 3 + c R v 2

theorem digitsPair (lab : Labels w u v t) (ok : Allowed R u v)
    (i j : Nat) (hi : i ≤ t) (hj : j ≤ t) :
    Helpers R w 1 2 (t+j) (c R (v.take j) 2 + i*j) := by
  have ind (a : Nat) : Independent R (u.take a) := by
    intro x hx y hy
    exact ok.1 _ (List.take_subset _ _ hx) _ (List.take_subset _ _ hy)
  have join : Joined R (u.take i) (v.take j) := by
    intro x hx y hy
    exact ok.2 _ (List.take_subset _ _ hx) _ (List.take_subset _ _ hy)
  have su := (List.sublist_append_left u v).trans lab.sub
  have av1 := canSelect lab.nd (((List.take_sublist i u).append (List.take_sublist j v)).trans lab.sub)
  have av2 := canSelect lab.nd ((List.take_sublist (t-i) u).trans su)
  have both : Helpers R w 1 _ _ _ := Helpers.add av2 (Helpers.add av1 Helpers.nil)
  have le : t-i ≤ t := by omega
  simp only [List.length_append,List.length_take,lab.lu,lab.lv,Nat.min_eq_left hi,
    Nat.min_eq_left hj,Nat.min_eq_left le,Nat.zero_add,linearCount (ind i) join 1,
    c1,independentZero (ind (t-i)) (show 0<1 by decide),Nat.add_zero] at both
  rw [show i+j+(t-i)=t+j by omega] at both
  exact both

theorem localFour (lab : Labels w u v t) (ok : Allowed R u v) :
    Covers (Row (w.length+4) (c R w 2+(3*t+1)) 3)
      (baseline3 R w v) (baseline3 R w v+(t*t-1)) := by
  intro q hq hq'
  have ht := Nat.mul_pos lab.pos lab.pos
  obtain ⟨i,j,hi,hj,eq,_⟩ := RowBounds.Digits.four t (q-baseline3 R w v) lab.pos (by omega)
  have a := digitsPair lab ok i 1 (by omega) lab.pos
  have b := digitsPair lab ok j t (by omega) (by omega)
  have one : c R (v.take 1) 2 = 0 := by
    have := cap R (v.take 1) 2
    rw [List.length_take,lab.lv,Nat.min_eq_left lab.pos,show B 1 2=0 by decide] at this
    omega
  rw [one,Nat.zero_add,Nat.mul_one] at a
  rw [show v.take t = v by rw [← lab.lv]; simp] at b
  have both := (a.combine b).row
  rw [show t+1+(t+t)=3*t+1 by omega,Nat.mul_comm j] at both
  unfold baseline3 at *
  rw [show q=c R w 3+(i+(c R v 2+t*j)) by omega]
  exact both

end GP.Digits
