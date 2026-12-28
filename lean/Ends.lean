import Repair
import Tile
import Higher
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


theorem distinctDesc (m : Nat) : (desc m).Nodup := by
  induction m with
  | zero => simp [desc]
  | succ m ih => rw [desc,List.nodup_cons];exact ⟨by rw [descMem];omega,ih⟩

theorem descSplit (a b : Nat) : desc (a+b)=segment a b ++ desc a := by
  induction b with
  | zero => simp [segment]
  | succ b ih => rw [← Nat.add_assoc,desc,ih,segment,List.cons_append]

def labels (m t : Nat) := segment (t+t) (m-(t+t)) ++ (desc t ++ segment t t)

theorem ordered {m t : Nat} (h : 2*t ≤ m) : (labels m t).Perm (desc m) := by
  have he : desc m = segment (t+t) (m-(t+t)) ++ (segment t t ++ desc t) := by
    have d := descSplit (t+t) (m-(t+t))
    rw [show t+t+(m-(t+t))=m by omega] at d
    rw [d,← descSplit t t]
  rw [he];exact (List.Perm.refl _).append List.perm_append_comm

theorem layout {m t : Nat} (h : 2*t ≤ m) (pos : 1 ≤ t) :
    Labels (labels m t) (desc t) (segment t t) t :=
  ⟨(ordered h).symm.nodup (distinctDesc m),List.sublist_append_right _ _,descLen t,segLen t t,pos⟩

theorem crossSmall (t : Nat) :
    Joined (edges (rectangle t (t*t))) (desc t) (segment t t) := by
  intro i hi j hj
  have l := (descMem _ _).mp hi
  have r := (segMem _ _ _).mp hj
  have hh := Nat.mul_le_mul_right t (show (j-t)+1 ≤ t by omega)
  rw [Nat.succ_mul] at hh
  simp [edges,rectangle,show i<j by omega,show ¬ j<t by omega]
  omega

theorem crossBig {p : Nat → Nat} {t : Nat} (large : ∀ i, i<t+t → i ≤ p i) :
    Joined (edges p) (desc t) (segment t t) := by
  intro i hi j hj
  have l := (descMem _ _).mp hi
  have r := (segMem _ _ _).mp hj
  have := large j r.2
  simp [edges,show i<j by omega,show i<p j by omega]

theorem getSpace {m t g : Nat} (sm : 2*t ≤ m) (pos : 1 ≤ t)
    (lo : t*t ≤ g) (hi : g+B t 2 ≤ B m 2) :
    Space (labels m t) (desc t) (segment t t) g := by
  have lab := layout sm pos
  have ord := ordered sm
  constructor
  · refine ⟨edges (rectangle t (t*t)),⟨leftFree t _ t (by omega),crossSmall t⟩,?_⟩
    rw [perm _ ord]
    have h := (rectangleCount t (m-t) (t*t)).1
    rw [Nat.add_sub_of_le (by omega : t ≤ m)] at h
    rw [h];omega
  · obtain ⟨T,ok,eq,_⟩ := clearPart lab (crossBig (p:=id) (by intro i _;exact Nat.le_refl i))
    have capT := cap (edges id) (desc t) 2
    rw [descLen] at capT
    rw [perm _ ord,perm (edges id) ord,complete id m 2 (fun i _ => Nat.le_refl _)] at eq
    exact ⟨T,ok,by rw [perm _ ord];omega⟩

def cliqueParam (a i : Nat) := if i<a then i else 0

theorem cliqueCnt {a m : Nat} (le : a ≤ m) (k : Nat) (hk : 0<k) :
    c (edges (cliqueParam a)) (desc m) (k+1)=B a (k+1) := by
  induction le with
  | refl => exact complete _ _ _ (by intro i h; simp [cliqueParam,h])
  | @step i le ih =>
    change a ≤ i at le
    rw [addNext,ih,show cliqueParam a i=0 by simp [cliqueParam,show ¬i<a by omega],
      Nat.min_eq_right (by omega),desc]
    cases k with
    | zero => omega
    | succ k => rfl

theorem upperEnd {m t g a : Nat} (sm : 2*t ≤ m) (pos : 1 ≤ t)
    (sp : Space (labels m t) (desc t) (segment t t) g)
    (hm : a ≤ m) (ha : 2*t ≤ a) (ed : B a 2 ≤ g+m) (cost : B t 2 ≤ m) :
    ∃ T : Relation, Allowed T (desc t) (segment t t) ∧ c T (labels m t) 2=g ∧
        B a 3 ≤ baseline3 T (labels m t) (segment t t)+m*m := by
  have lab := layout sm pos
  have ord := ordered sm
  have hp (i : Nat) (hi : i<t+t) : i ≤ cliqueParam a i := by
    simp [cliqueParam,show i<a by omega]
  obtain ⟨S,ok,eq,_,tri,_⟩ := clearPart lab (crossBig hp)
  obtain ⟨T,okT,edge,_,change⟩ := adjust lab sp ok
  have len := ord.length_eq
  rw [descLen] at len
  rw [perm (edges _) ord,cliqueCnt hm 1 (by decide)] at eq
  rw [perm (edges _) ord,cliqueCnt hm 2 (by decide),len] at tri
  rw [len] at change
  simp only [show 1+1=2 by rfl,show 2+1=3 by rfl] at eq tri
  have capU := cap (edges (cliqueParam a)) (desc t) 2
  rw [descLen] at capU
  have hh : c (edges (cliqueParam a)) (desc t) 2 + (c S (labels m t) 2-g) ≤ m := by omega
  have bound := Nat.mul_le_mul_right m hh
  rw [Nat.add_mul] at bound
  refine ⟨T,okT,edge,?_⟩
  unfold baseline3
  omega

end GP.Digits
