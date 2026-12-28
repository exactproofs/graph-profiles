/- Exact realization and counting on Lean 4.14.0.
   The fixed-margin proof is followed by extensions to clique counts.
   The declarations below state their hypotheses explicitly. -/
import Init

-- Panel
namespace GP
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Model (G I : Type) where
  size : G → Nat
  c : I → G → Nat
  d : I → Nat
  join : G → G → G
  nil : G
  positive : ∀ i, 0 < d i
  weight : ∀ x y, size (join x y) = size x + size y
  add : ∀ i x y, c i (join x y) = c i x + c i y
  empty : size nil = 0

namespace Model
variable {G I : Type} (M : Model G I) [DecidableEq I]

def tick (i j : I) (b : Nat) := if j=i then b else 0
theorem tickAdd (i j : I) (a b : Nat) : tick i j (a+b)=tick i j a + tick i j b := by
  by_cases h : j=i <;> simp [tick,h]

def Dial (i : I) (u cost : Nat) := ∃ x : G, M.size x ≤ cost ∧
  ∀ k : Nat, k ≤ u → ∃ y : G, M.size y = M.size x ∧
    ∀ j, M.c j y = M.c j x + tick i j k

def Pure (i : I) (B : Nat) := ∀ t : Nat, 0<t → ∃ x y : G,
  M.size x ≤ B*t ∧ M.size y = M.size x ∧
  ∀ j, M.c j y = M.c j x + tick i j (t^M.d i)

theorem zeroDial (i : I) : M.Dial i 0 0 := by
  refine ⟨M.nil, Nat.le_of_eq M.empty, ?_⟩
  intro k hk
  exact ⟨M.nil, rfl, fun j => by simp [tick,show k=0 by omega]⟩

theorem shrink {i : I} {u v a b : Nat} (h : M.Dial i u a) (l : v≤u) (r : a≤b) :
    M.Dial i v b := by
  obtain ⟨x,g,s⟩:=h
  exact ⟨x,Nat.le_trans g r,fun k hk => s k (Nat.le_trans hk l)⟩

theorem widen {i : I} {u a B t : Nat} (p : M.Pure i B) (h : M.Dial i u a)
    (pos : 0<t) (l : t^M.d i ≤ u+1) : M.Dial i (u+t^M.d i) (a+B*t) := by
  obtain ⟨x,g,r⟩:=h
  obtain ⟨y,z,b,e,w⟩:=p t pos
  refine ⟨M.join x y, by rw [M.weight];omega, ?_⟩
  intro k hk
  by_cases h : k≤u
  · obtain ⟨v,f,a⟩:=r k h
    refine ⟨M.join v y,by rw [M.weight,M.weight,f],?_⟩
    intro j
    rw [M.add,M.add,a];omega
  · obtain ⟨v,f,s⟩:=r (k-t^M.d i) (by omega)
    refine ⟨M.join v z,by rw [M.weight,M.weight,f,e],?_⟩
    intro j
    have q:=tickAdd i j (k-t^M.d i) (t^M.d i)
    rw [Nat.sub_add_cancel (by omega : t^M.d i ≤ k)] at q
    rw [M.add,M.add,s,w,q];omega

theorem many {i : I} {u a B t : Nat} (p : M.Pure i B) (h : M.Dial i u a)
    (pos : 0<t) (l : t^M.d i ≤ u+1) (r : Nat) :
    M.Dial i (u+r*t^M.d i) (a+r*(B*t)) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc]
    exact M.widen p ih pos (by omega)

theorem dial {i : I} {B : Nat} (p : M.Pure i B) (s : Nat) :
    M.Dial i (s^M.d i) ((3^M.d i*B)*s) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases small : s ≤ 1
    · cases s with
      | zero => simpa [Nat.zero_pow (M.positive i)] using M.zeroDial i
      | succ s =>
        have := Nat.mul_le_mul_right B (show 1 ≤ 3^M.d i from Nat.pow_pos (by decide))
        have g := M.widen p (M.zeroDial i) (t:=1) (by decide) (by simp)
        exact M.shrink g (by simp [show s=0 by omega]) (by simp [show s=0 by omega];omega)
    let t := s/2
    have ht : 0<t := by unfold t; omega
    have a : 2*t ≤ s := by unfold t;omega
    have b : s ≤ 3*t := by unfold t;omega
    have h := ih t (by omega)
    have v := M.many p h ht (by omega) (3^M.d i-1)
    apply M.shrink v
    · have r:=Nat.pow_le_pow_left b (M.d i)
      rw [Nat.mul_pow] at r
      have h3 : 1≤3^M.d i := Nat.pow_pos (by decide)
      rw [Nat.add_comm,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel h3]
      exact r
    · have k := Nat.mul_le_mul_left ((3^M.d i)*B) a
      rw [Nat.mul_left_comm _ 2, Nat.two_mul] at k
      have j := Nat.mul_le_mul_right (B*t) (Nat.sub_le (3^M.d i) 1)
      rw [← Nat.mul_assoc (3^M.d i)] at j
      omega

end Model
end GP

-- Box
namespace GP.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {G I : Type} (M : Model G I) [DecidableEq I]

def Box (P : I → Prop) (s b : Nat) := ∃ x : G, M.size x ≤ b ∧
  ∀ v : I → Nat, (∀ j, v j ≤ s^M.d j) → (∀ j, ¬ P j → v j=0) →
    ∃ y : G, M.size y = M.size x ∧ ∀ j, M.c j y = M.c j x + v j

def Raw (i : I) (B : Nat) := ∀ t : Nat, 0<t → ∃ x y : G,
  M.size x ≤ B*t ∧ M.size y = M.size x ∧
  (∀ j, M.c j x ≤ (B*t)^M.d j ∧ M.c j y ≤ (B*t)^M.d j) ∧
  ∀ j, M.d j ≤ M.d i → M.c j y = M.c j x + tick i j (t^M.d i)

theorem gather (P : I → Prop) (h : ∀ i, P i → ∃ B, M.Pure i B) (l : List I) :
    ∃ C : Nat, ∀ s, M.Box (fun j => P j ∧ j∈l) s (C*s) := by
  induction l with
  | nil =>
    refine ⟨0,fun s => ⟨M.nil, by rw [M.empty];omega,?_⟩⟩
    intro v _ z
    exact ⟨M.nil,rfl,fun j => by rw [z j (by simp),Nat.add_zero]⟩
  | cons i l ih =>
    obtain ⟨C,g⟩:=ih
    by_cases pi : P i
    · obtain ⟨B,hp⟩:=h i pi
      refine ⟨C+3^M.d i*B,?_⟩
      intro s
      obtain ⟨x,a,u⟩:=g s
      obtain ⟨y,b,w⟩:=M.dial hp s
      refine ⟨M.join x y,by rw [M.weight,Nat.add_mul];omega,?_⟩
      intro v bd z
      let f := fun j => if j=i then 0 else v j
      have g1 (j : I) : f j ≤ s^M.d j := by unfold f;split;exact Nat.zero_le _;exact bd j
      have g2 (j : I) (q : ¬(P j ∧ j∈l)) : f j=0 := by
        unfold f
        split
        · rfl
        · rename_i e;exact z j (by simpa [e] using q)
      obtain ⟨x',r,t⟩:=u f g1 g2
      obtain ⟨y',r',t'⟩:=w (v i) (bd i)
      refine ⟨M.join x' y',by rw [M.weight,M.weight,r,r'],?_⟩
      intro j
      have e : f j + tick i j (v i) = v j := by
        by_cases k : j=i <;> simp [f,tick,k]
      rw [M.add,M.add,t,t'];omega
    · refine ⟨C,?_⟩
      intro s
      obtain ⟨x,a,u⟩:=g s
      refine ⟨x,a,?_⟩
      intro v bd z
      apply u v bd
      intro j q
      apply z
      simp only [List.mem_cons]
      rintro ⟨pj,e|e⟩
      · exact pi (e ▸ pj)
      · exact q ⟨pj,e⟩

theorem mask (l : List I) (all : ∀ i, i ∈ l)
    (P : I → Prop) (h : ∀ i, P i → ∃ B, M.Pure i B) :
    ∃ C : Nat, ∀ s, M.Box P s (C*s) := by
  obtain ⟨C,g⟩:=M.gather P h l
  exact ⟨C,fun s => by simpa only [all,and_true] using g s⟩

theorem isolate {i : I} {B C : Nat} (raw : M.Raw i B)
    (panel : ∀ s, M.Box (fun j => M.d i < M.d j) s (C*s)) :
    M.Pure i (B+C*B) := by
  intro t pos
  obtain ⟨x,y,b,e,u,w⟩:=raw t pos
  obtain ⟨z,r,h⟩:=panel (B*t)
  let f := fun (a : G) j => if M.d i < M.d j then M.c j a else 0
  have supp (a : G) (j : I) (k : ¬M.d i < M.d j) : f a j=0 := by simp [f,k]
  obtain ⟨v,m,vh⟩:=h (f y) (by intro j;unfold f;split;exact (u j).2;exact Nat.zero_le _) (supp y)
  obtain ⟨v',m',vh'⟩:=h (f x) (by intro j;unfold f;split;exact (u j).1;exact Nat.zero_le _) (supp x)
  refine ⟨M.join x v,M.join y v',?_,?_,?_⟩
  · rw [M.weight,Nat.add_mul,Nat.mul_assoc,m];omega
  · rw [M.weight,M.weight,m,m',e]
  intro j
  rw [M.add,M.add,vh,vh']
  by_cases k : M.d i < M.d j
  · have ne : j≠i := by rintro rfl;omega
    simp only [f,if_pos k,tick,if_neg ne];omega
  · rw [supp _ _ k,supp _ _ k,w j (by omega)];omega

theorem reservoir (l : List I) (all : ∀ i, i∈l) (K : Nat) (bound : ∀ i, M.d i ≤ K)
    (raw : ∀ i, ∃ B, M.Raw i B) :
    ∃ C : Nat, ∀ s, M.Box (fun _ => True) s (C*s) := by
  have step (n : Nat) (i : I) (h : K < M.d i + n) : ∃ B, M.Pure i B := by
    induction n generalizing i with
    | zero => have := bound i;omega
    | succ n ih =>
      obtain ⟨B,p⟩:=raw i
      obtain ⟨C,r⟩:=M.mask l all (fun j => M.d i < M.d j)
        (fun j hj => ih j (by omega))
      exact ⟨_,M.isolate p r⟩
  exact M.mask l all _ (fun i _ => step (K+1) i (by omega))

end GP.Model

-- Repair
namespace GP.Model
set_option maxHeartbeats 4000000
variable {G I : Type} (M : Model G I)

def Corrects (s : Nat) (x : G) := ∀ (base : G) (a : I → Nat),
  (∀ j, M.c j base + M.c j x ≤ a j + s^M.d j ∧
        a j ≤ M.c j base + M.c j x + s^M.d j) →
  ∃ y : G, M.size y=M.size x ∧ ∀ j, M.c j (M.join base y)=a j

def Absorbs := ∃ C : Nat, ∀ s : Nat, ∃ x, M.size x ≤ C*s ∧ M.Corrects s x

theorem absorb (box : ∃ C : Nat, ∀ s, M.Box (fun _ => True) s (C*s)) : M.Absorbs := by
  obtain ⟨C,h⟩:=box
  refine ⟨C*2,?_⟩
  intro s
  obtain ⟨z,b,f⟩:=h (2*s)
  let r := fun j => s^M.d j
  have two (j : I) : r j+r j ≤ (2*s)^M.d j := by
    have g:=Nat.pow_le_pow_right (by decide : 0<2) (M.positive j)
    rw [Nat.pow_one] at g
    rw [Nat.mul_pow, ← Nat.two_mul]
    exact Nat.mul_le_mul_right _ g
  obtain ⟨x,e,t⟩:=f r (fun j => Nat.le_trans (Nat.le_add_right _ _) (two j)) (by simp)
  refine ⟨x,by rw [e,Nat.mul_assoc];exact b,?_⟩
  intro base a l
  let v := fun j => a j - (M.c j base + M.c j z)
  have interval (j : I) : v j ≤ (2*s)^M.d j ∧ M.c j base + M.c j z + v j=a j := by
    have g:=l j
    rw [t] at g
    have d:=two j
    unfold r at g d
    unfold v
    omega
  obtain ⟨y,e',u⟩:=f v (fun j => (interval j).1) (by simp)
  refine ⟨y,e'.trans e.symm,?_⟩
  intro j
  rw [M.add,u,←Nat.add_assoc]
  exact (interval j).2

def Profile (n : Nat) (a : I → Nat) := ∃ x, M.size x=n ∧ ∀ j, M.c j x=a j

def Near (n s : Nat) (a : I → Nat) (x : G) := ∃ base,
  M.size base + M.size x=n ∧ ∀ j,
  M.c j base + M.c j x ≤ a j + s^M.d j ∧ a j ≤ M.c j base + M.c j x + s^M.d j

theorem transfer (h : M.Absorbs) : ∃ C : Nat, ∀ s : Nat, ∃ x, M.size x ≤ C*s ∧
    ∀ n a, M.Near n s a x → M.Profile n a := by
  obtain ⟨C,g⟩:=h
  refine ⟨C,?_⟩
  intro s
  obtain ⟨x,b,t⟩:=g s
  refine ⟨x,b,?_⟩
  rintro n a ⟨w,e,j⟩
  obtain ⟨v,l,r⟩:=t w a j
  exact ⟨M.join w v,by rw [M.weight,l,e],r⟩

end GP.Model

-- Difference
namespace GP
set_option maxHeartbeats 4000000
abbrev Word := List Nat
abbrev Obs := Word → Int

def sumSub : Word → Obs → Word → Int
  | [], f, x => f x
  | a::w, f, x => sumSub w f x + sumSub w f (x++[a])

theorem sumCat (w v : Word) (f : Obs) (x : Word) :
    sumSub (w++v) f x = sumSub w (sumSub v f) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => 
    change sumSub (a::(w++v)) f x = _
    rw [sumSub,ih,ih,sumSub]

theorem sumDiff (w : Word) (f g : Obs) (x : Word) :
    sumSub w f x - sumSub w g x = sumSub w (fun z => f z-g z) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [sumSub,←ih]
    omega

theorem sumZero (w : Word) (f : Obs) (x : Word)
    (h : ∀ z : Word, x.length ≤ z.length → f z=0) :
    sumSub w f x=0 := by
  induction w generalizing x with
  | nil => exact h x (Nat.le_refl _)
  | cons a w ih =>
    rw [sumSub,ih x h,ih (x++[a]) (fun z hz => h z (by simp at hz;omega)),Int.add_zero]

theorem first (t a : Nat) (f : Obs) (x : Word)
    (h : ∀ z : Word, x.length+1 < z.length → f z=0) :
    sumSub (List.replicate t a) f x - f x = t * f (x++[a]) := by
  have one (s : Nat) : sumSub (List.replicate s a) f (x++[a])=f (x++[a]) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [List.replicate_succ,sumSub,ih,sumZero _ _ _ (by intro z hz;simp at hz;apply h;omega),Int.add_zero]
  induction t with
  | zero => simp [sumSub]
  | succ t ih =>
    rw [List.replicate_succ,sumSub,one,Int.ofNat_add,Int.ofNat_one,Int.add_mul,Int.one_mul]
    omega

def mixed (t : Nat) : Word → Obs → Word → Int
  | [], f, x => f x
  | a::l, f, x =>
    sumSub (List.replicate t a) (mixed t l f) x - mixed t l f x

theorem leading (t : Nat) (l : Word) (f : Obs) (x : Word)
    (h : ∀ z : Word, x.length+l.length < z.length → f z=0) :
    mixed t l f x = (t:Int)^l.length * f (x++l) := by
  induction l generalizing x with
  | nil => simp [mixed,Int.pow_zero]
  | cons a l ih =>
    have zero (z : Word) (hz : x.length+1<z.length) : mixed t l f z=0 := by
      rw [ih z (by intro v hv;apply h;simp;omega),h (z++l) (by simp;omega),Int.mul_zero]
    rw [mixed,first t a _ x zero,ih (x++[a]) (by intro z hz; apply h; simp at *;omega)]
    simp only [List.length_cons,List.append_assoc,List.singleton_append,Int.pow_succ]
    rw [← Int.mul_assoc,Int.mul_comm (t:Int)]

end GP

-- Selection
namespace GP
set_option maxHeartbeats 4000000

theorem reindex (w : Word) (e : Nat → Nat) (f : Obs) (x y : Word) :
    sumSub (w.map e) f (x++y.map e) = sumSub w (fun z => f (x++z.map e)) y := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,sumSub,sumSub,ih,←ih (y++[a])]
    simp

theorem constantZero (w : Word) (f : Obs) (x : Word)
    (h : ∀ z : Word, x.length < z.length → f z=0) :
    sumSub w f x=f x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [sumSub,ih,sumZero _ _ _ (by intro z hz;simp at hz;apply h;omega),Int.add_zero]

theorem punctured (w : Word) (f : Obs) (h : ∀ z : Word, 0<z.length → f z=0) :
    sumSub w f []=f [] := constantZero w f [] h

theorem extend (a : Int) (f : Obs) (w : Word) :
    sumSub w (fun z => (if z=[] then a else 0)+f z) [] = a+sumSub w f [] := by
  let g : Obs := fun z => (if z=[] then a else 0)+f z
  have r:=sumDiff w g f []
  have e:=punctured w (fun z => g z - f z) (by
    intro z h
    have ne : z≠[] := by rintro rfl;simp at h
    simp [g,ne])
  rw [e] at r
  have z : g [] - f []=a := by simp [g]
  change sumSub w g [] - sumSub w f [] = g [] - f [] at r
  rw [z] at r
  change sumSub w g []=_
  omega

theorem nonneg (w x : Word) (f : Obs) (h : ∀ z, 0≤f z) : 0≤sumSub w f x := by
  induction w generalizing x with
  | nil => exact h _
  | cons a w ih => rw [sumSub];exact Int.add_nonneg (ih x) (ih _)

theorem oneMore (n q : Nat) : n^(q+1)+n^q≤(n+1)^(q+1) := by
  rw [Nat.pow_succ,Nat.pow_succ]
  have v := Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (Nat.le_succ n) q)
  rwa [Nat.mul_add,Nat.mul_one] at v

theorem countBound (w x : Word) (f : Obs) (d : Nat)
    (h : ∀ z, f z≤1) (supp : ∀ z : Word, z.length≠x.length+d → f z=0) :
    sumSub w f x ≤ ((w.length^d:Nat):Int) := by
  induction w generalizing x d with
  | nil =>
    cases d with
    | zero => simpa [sumSub] using h x
    | succ d => rw [sumSub,supp x (by omega)];omega
  | cons a w ih =>
    cases d with
    | zero =>
      rw [constantZero _ _ _ (by intro z hz; apply supp;omega)]
      simpa using h x
    | succ d =>
      have u:=ih x (d+1) supp
      have v:=ih (x++[a]) d (by intro z hz;apply supp;simp at hz;omega)
      have q:=oneMore w.length d
      rw [sumSub,List.length_cons]
      omega

end GP

-- Graph
namespace GP
set_option maxHeartbeats 4000000

structure Relation where
  edge : Nat → Nat → Bool
  sym : ∀ a b, edge a b=edge b a
  irr : ∀ a, edge a a=false

def left (a : Nat) := 2*a
def right (a : Nat) := 2*a+1

def sep (R S : Relation) : Relation where
  edge a b := if a%2=b%2 then
    (if a%2=0 then R.edge (a/2) (b/2) else S.edge (a/2) (b/2)) else false
  sym a b := by
    by_cases h : a%2=b%2
    · simp only [h,if_true,R.sym (a/2) (b/2),S.sym (a/2) (b/2)]
    · simp [h,Ne.symm h]
  irr a := by simp [R.irr,S.irr]

def table (R : Relation) (w : Word) := w.map fun a => w.map (R.edge a)

theorem tabMap {R S : Relation} {e : Nat → Nat} (h : ∀ a b, S.edge (e a) (e b)=R.edge a b)
    (w : Word) : table S (w.map e)=table R w := by
  simp only [table,List.map_map,Function.comp_def,h]

theorem tabL (R S : Relation) (w : Word) : table (sep R S) (w.map left)=table R w := by
  apply tabMap
  intro a b
  simp only [left,sep]
  rw [show 2*a%2=0 by omega,show 2*b%2=0 by omega,show 2*a/2=a by omega,show 2*b/2=b by omega]
  simp

theorem tabR (R S : Relation) (w : Word) : table (sep R S) (w.map right)=table S w := by
  apply tabMap
  intro a b
  simp only [right,sep]
  rw [show (2*a+1)%2=1 by omega,show (2*b+1)%2=1 by omega,show (2*a+1)/2=a by omega,
      show (2*b+1)/2=b by omega]
  simp

/-- Vertices are positions. Identical labels represent independent twins. -/
structure Graph where
  rel : Relation
  w : Word

namespace Graph
def size (A : Graph) := A.w.length
def join (A B : Graph) : Graph := ⟨sep A.rel B.rel, A.w.map left ++ B.w.map right⟩
def empty : Graph := ⟨⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩,[]⟩
def Iso (T A : Graph) := ∃ v, List.Perm v T.w ∧ table T.rel v=table A.rel A.w
def Connected (T : Graph) := ∀ A B : Graph, 0<A.size → 0<B.size → ¬T.Iso (A.join B)

theorem self (T : Graph) : T.Iso T := ⟨T.w,List.Perm.refl _,rfl⟩
theorem isoLength {T A : Graph} (h : T.Iso A) : T.size=A.size := by
  obtain ⟨v,p,e⟩:=h
  have t:=congrArg List.length e
  simp [table] at t
  exact p.length_eq.symm.trans t

noncomputable def hit (T : Graph) (R : Relation) (v : Word) : Int := by
  classical
  exact if T.Iso ⟨R,v⟩ then 1 else 0

theorem miss (T : Graph) (R : Relation) (v : Word) (h : v.length≠T.size) : T.hit R v=0 := by
  have e : ¬T.Iso ⟨R,v⟩ := fun t => h (isoLength t).symm
  simp [hit,e]

theorem single (T : Graph) (R S : Relation) (u v : Word)
    (h : table R u=table S v) : T.hit R u=T.hit S v := by
  unfold hit Iso
  dsimp only
  rw [h]

theorem splitHit (T : Graph) (co : T.Connected) (pos : 0<T.size) (R S : Relation) (x y : Word) :
    T.hit (sep R S) (x.map left ++ y.map right) =
    (if y=[] then T.hit R x else 0) + (if x=[] then T.hit S y else 0) := by
  cases x with
  | nil =>
    have u:=T.miss R [] (by simp;omega)
    simp [u,T.single _ _ _ _ (tabR R S y)]
  | cons a x =>
    cases y with
    | nil => simpa using T.single _ _ _ _ (tabL R S (a::x))
    | cons b y =>
      have h := co ⟨R,a::x⟩ ⟨S,b::y⟩ (by simp [size]) (by simp [size])
      unfold join at h
      simp [hit];exact h

noncomputable def count (T A : Graph) := (sumSub A.w (T.hit A.rel) []).toNat
theorem eval (T A : Graph) : (T.count A:Int)=sumSub A.w (T.hit A.rel) [] := by
  apply Int.toNat_of_nonneg
  apply nonneg
  intro z;unfold hit;split <;> decide

theorem bounded (T A : Graph) : T.count A ≤ A.size^T.size := by
  have h:= countBound A.w [] (T.hit A.rel) T.size
    (by intro z;unfold hit;split <;> decide) (by intro z hz; apply T.miss;simpa using hz)
  rw [← T.eval A] at h
  exact Int.ofNat_le.mp h
theorem inner (T : Graph) (co : T.Connected) (pos : 0<T.size) (R S : Relation) (x v : Word) :
    sumSub (v.map right) (T.hit (sep R S)) (x.map left) =
    (if x=[] then sumSub v (T.hit S) [] else 0)+T.hit R x := by
  have g := reindex v right (T.hit (sep R S)) (x.map left) []
  rw [List.map_nil,List.append_nil] at g
  rw [g]
  simp only [T.splitHit co pos]
  by_cases h : x=[]
  · subst x
    have e:=T.miss R [] (by simp;omega)
    simp [e]
  · simp only [if_neg h,Int.add_zero,Int.zero_add]
    rw [punctured _ _ (by
      intro z hz
      have e : z≠[] := by rintro rfl;simp at hz
      simp [e])]
    simp

theorem additive (T : Graph) (co : T.Connected) (pos : 0<T.size) (A B : Graph) :
    T.count (A.join B) = T.count A + T.count B := by
  have g := reindex A.w left (sumSub (B.w.map right) (T.hit (sep A.rel B.rel))) [] []
  simp only [List.nil_append,List.map_nil,T.inner co pos,extend] at g
  have r:=T.eval (A.join B)
  simp only [join,sumCat] at r
  rw [g] at r
  rw [← T.eval B,← T.eval A] at r
  exact Int.ofNat_inj.mp (r.trans (by rw [Int.ofNat_add,Int.add_comm]))
end Graph
end GP

-- Parity
namespace GP
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {G I : Type} (M : Model G I)

structure Seed (M : Model G I) (i : I) [DecidableEq I] where
  l : Word
  len : l.length=M.d i
  make : Word → G
  card : ∀ w, M.size (make w)=w.length
  f : I → Obs
  eval : ∀ j w, (M.c j (make w) : Int) = sumSub w (f j) []
  support : ∀ j z, z.length≠M.d j → f j z=0
  basis : ∀ j, M.d j = M.d i → f j l=(if j=i then 1 else 0 : Int)

def fee (l w : Word) (t : Nat) := 2^l.length*(w.length+l.length*t)

variable [DecidableEq I]

theorem parity (zeroNil : ∀ j, M.c j M.nil=0) {i : I} (S : Seed M i) (t : Nat) (l w : Word) :
    ∃ x y : G, M.size x ≤ fee l w t ∧ M.size y ≤ fee l w t ∧
      (l.length=0 → M.size y=M.size x+w.length) ∧
      (l.length=1 → M.size y=M.size x+t) ∧
      (2≤l.length → M.size y=M.size x) ∧
      ∀ j, (M.c j y : Int) - M.c j x=sumSub w (mixed t l (S.f j)) [] := by
  induction l generalizing w with
  | nil =>
    refine ⟨M.nil,S.make w,?_,?_,?_,?_,?_,?_⟩
    · simp [M.empty]
    · simp [S.card,fee]
    · simp [S.card,M.empty]
    · simp
    · simp
    intro j
    rw [zeroNil,S.eval];simp; rfl
  | cons a l ih =>
    obtain ⟨x,y,b,c,r,u,h,q⟩:=ih w
    obtain ⟨X,Y,B,C,R,U,H,Q⟩:=ih (w++List.replicate t a)
    have bd : fee l w t ≤ fee l (w++List.replicate t a) t := by
      unfold fee;apply Nat.mul_le_mul_left;simp
    have total : fee (a::l) w t = fee l (w++List.replicate t a) t + fee l (w++List.replicate t a) t := by
      simp only [fee,List.length_cons,Nat.pow_succ,Nat.succ_mul,List.length_append,List.length_replicate]
      rw [show w.length+(l.length*t+t)=w.length+t+l.length*t by omega,Nat.mul_right_comm,Nat.mul_two]
    refine ⟨M.join X y,M.join Y x,?_,?_,?_,?_,?_,?_⟩
    · rw [M.weight,total];omega
    · rw [M.weight,total];omega
    · simp
    · simp only [List.length_cons,List.length_append,List.length_replicate] at *
      rw [M.weight,M.weight];omega
    · simp only [List.length_cons] at *
      rw [M.weight,M.weight];omega
    intro j
    rw [M.add,M.add,Int.ofNat_add,Int.ofNat_add]
    specialize Q j
    specialize q j
    rw [sumCat] at Q
    have link : sumSub w (mixed t (a::l) (S.f j)) [] =
        sumSub w (sumSub (List.replicate t a) (mixed t l (S.f j))) [] -
        sumSub w (mixed t l (S.f j)) [] := by
      rw [sumDiff]
      rfl
    rw [link,←Q,←q];omega

theorem getRaw (bound : ∀ j g, M.c j g ≤ (M.size g)^M.d j) {i : I} (big : 2≤M.d i)
    (S : Seed M i) : M.Raw i (2^M.d i*M.d i) := by
  intro t _
  have z (j : I) : M.c j M.nil=0 := by
    have e:=bound j M.nil
    rw [M.empty,Nat.zero_pow (M.positive j)] at e;omega
  obtain ⟨x,y,b,_,_,_,e,q⟩:=parity M z S t S.l []
  have l:=e (by rw [S.len];exact big)
  simp only [fee,List.length_nil,Nat.zero_add,S.len,←Nat.mul_assoc] at b
  refine ⟨x,y,b,l,?_,?_⟩
  · intro j
    exact ⟨Nat.le_trans (bound j x) (Nat.pow_le_pow_left b _),
      Nat.le_trans (bound j y) (Nat.pow_le_pow_left (by rw [l];exact b) _)⟩
  intro j hj
  specialize q j
  have v (w : Word) (g : ([]:Word).length+S.l.length<w.length) : S.f j w=0 := by
    apply S.support
    rw [S.len] at g; omega
  rw [sumSub,leading _ _ _ _ v,List.nil_append,S.len] at q
  by_cases a : j=i
  · subst j
    have cp (d : Nat) : (t:Int)^d=((t^d:Nat):Int) := by
      induction d with
      | zero => rw [Int.pow_zero,Nat.pow_zero];rfl
      | succ d ih => rw [Int.pow_succ,Nat.pow_succ,Int.ofNat_mul,ih]
    rw [S.basis i rfl,if_pos rfl,Int.mul_one,cp] at q
    rw [Model.tick,if_pos rfl];omega
  · have u : S.f j S.l=0 := by
      by_cases w : M.d j=M.d i
      · rw [S.basis j w,if_neg a]
      · exact S.support j S.l (by rw [S.len];omega)
    rw [u,Int.mul_zero] at q
    rw [Model.tick,if_neg a];omega

end GP

-- Exact
namespace GP
set_option maxHeartbeats 4000000
variable {I : Type}

structure Family (I : Type) where
  T : I → Graph
  big : ∀ i, 2≤(T i).size
  connected : ∀ i, (T i).Connected
  different : ∀ i j, (T j).Iso (T i) → j=i
  indices : List I
  covers : ∀ i, i∈indices

namespace Family
variable (F : Family I)
noncomputable def model : Model Graph I where
  size := Graph.size
  c i := (F.T i).count
  d i := (F.T i).size
  join := Graph.join
  nil := Graph.empty
  positive i := Nat.lt_of_lt_of_le (by decide : 0<2) (F.big i)
  weight x y := by simp [Graph.join,Graph.size]
  add i := (F.T i).additive (F.connected i) (by have := F.big i;omega)
  empty := rfl

noncomputable def seed [DecidableEq I] (i : I) : Seed F.model i where
  l := (F.T i).w
  len := rfl
  make w := ⟨(F.T i).rel,w⟩
  card _ := rfl
  f j := (F.T j).hit (F.T i).rel
  eval j w := (F.T j).eval _
  support j z h := (F.T j).miss _ z h
  basis j _ := by
    change (F.T j).hit (F.T i).rel (F.T i).w=_
    unfold Graph.hit
    by_cases h : j=i
    · subst j;rw [if_pos (Graph.self _),if_pos rfl]
    · rw [if_neg (fun e => h (F.different i j e)),if_neg h]

theorem maximum (l : List I) : ∃ K : Nat, ∀ i∈l, F.model.d i ≤ K := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons i l ih =>
    obtain ⟨k,g⟩:=ih
    refine ⟨k+F.model.d i,?_⟩
    intro j h
    rcases List.mem_cons.mp h with e|e
    · subst j;omega
    · have :=g j e;omega

theorem box : ∃ C : Nat, ∀ s, F.model.Box (fun _ => True) s (C*s) := by
  classical
  obtain ⟨K,b⟩:=F.maximum F.indices
  apply F.model.reservoir F.indices F.covers K (fun i => b i (F.covers i))
  intro i
  exact ⟨_,getRaw F.model (fun j g => (F.T j).bounded g) (F.big i) (F.seed i)⟩

theorem exactCorrection :
    ∃ C : Nat, ∀ s : Nat, ∃ X : Graph, X.size ≤ C*s ∧
      ∀ (A : Graph) (a : I → Nat),
      (∀ j, (F.T j).count A + (F.T j).count X ≤ a j + s^(F.T j).size ∧
        a j ≤ (F.T j).count A + (F.T j).count X + s^(F.T j).size) →
        ∃ Y : Graph, Y.size=X.size ∧ ∀ j, (F.T j).count (A.join Y)=a j :=
  F.model.absorb F.box

theorem exactTransfer :
    ∃ C : Nat, ∀ s : Nat, ∃ X : Graph, X.size ≤ C*s ∧
      ∀ (n : Nat) (a : I → Nat),
      (∃ A : Graph, A.size + X.size=n ∧
       ∀ j, (F.T j).count A + (F.T j).count X ≤ a j + s^(F.T j).size ∧
        a j ≤ (F.T j).count A + (F.T j).count X + s^(F.T j).size) →
        ∃ Z : Graph, Z.size=n ∧ ∀ j, (F.T j).count Z=a j :=
  F.model.transfer (F.model.absorb F.box)

end Family
end GP

-- Grid
namespace GP
set_option maxHeartbeats 4000000
variable {I : Type}

theorem finiteNat (P : Nat) (Q : Nat → Nat → Prop)
    (h : ∀ a≤P, ∃ N, ∀ n≥N, Q a n) :
    ∃ N, ∀ n≥N, ∀ a≤P, Q a n := by
  induction P with
  | zero =>
    obtain ⟨N,g⟩:=h 0 (Nat.le_refl _)
    exact ⟨N,fun n e a l => by rw [show a=0 by omega];exact g n e⟩
  | succ p ih =>
    obtain ⟨N,g⟩:=ih (fun a l => h a (by omega))
    obtain ⟨M,f⟩:=h (p+1) (Nat.le_refl _)
    refine ⟨N+M,?_⟩
    intro n e a l
    by_cases b : a=p+1
    · rw [b];exact f n (by omega)
    · exact g n (by omega) a (by omega)

theorem finiteGrid (P : Nat) (Q : (I → Nat) → Nat → Prop)
    (h : ∀ a : I → Nat, (∀ j, a j≤P) → ∃ N, ∀ n≥N, Q a n)
    (l : List I) (cover : ∀ i, i ∈ l) :
    ∃ N, ∀ n≥N, ∀ a : I → Nat, (∀ j, a j≤P) → Q a n := by
  classical
  have work (L : List I) (v : I → Nat) (b : ∀ j, v j≤P) :
      ∃ N, ∀ n≥N, ∀ a : I → Nat, (∀ j, a j≤P) → (∀ j, j∉L → a j=v j) → Q a n := by
    induction L generalizing v with
    | nil =>
      obtain ⟨N,g⟩:=h v b
      refine ⟨N,?_⟩
      intro n e a _ p
      rw [funext (fun j => p j (by simp))]
      exact g n e
    | cons i t ih =>
      let u := fun (x : Nat) j => if j=i then x else v j
      let S := fun x n => ∀ a : I → Nat, (∀ j, a j≤P) → (∀ j, j∉t → a j=u x j) → Q a n
      have hh (x : Nat) (q : x≤P) : ∃ N, ∀ n≥N,S x n := by
        apply ih (u x)
        intro j;unfold u;split;exact q;exact b j
      obtain ⟨N,g⟩:=finiteNat P S hh
      refine ⟨N,?_⟩
      intro n e a r p
      apply g n e (a i) (r i) a r
      intro j m
      by_cases z : j=i
      · simp [u,z]
      · simp [u,z,p j (by simp [z,m])]
  obtain ⟨N,g⟩:=work l (fun _ => 0) (fun _ => Nat.zero_le _)
  exact ⟨N,fun n e a b => g n e a b (fun j hj => False.elim (hj (cover j)))⟩

namespace Family
variable (F : Family I)
def Fits (p : I → Nat) (q L n : Nat) :=
  ∃ A : Graph, A.size=n ∧ ∀ j,
    L*((F.T j).count A*q) ≤ L*(p j*n^(F.T j).size)+q*n^(F.T j).size ∧
    L*(p j*n^(F.T j).size) ≤ L*((F.T j).count A*q)+q*n^(F.T j).size

def Feasible (p : I → Nat) (q : Nat) :=
  0<q ∧ ∀ L : Nat, ∃ N : Nat, ∀ n≥N, F.Fits p q L n

def Interior (a : I → Nat) (n L : Nat) :=
  (∀ j, n^(F.T j).size ≤ L*a j ∧ a j ≤ n^(F.T j).size) ∧
  ∀ (p : I → Nat) (q : Nat), 0<q → (∀ j,
    L*(p j*n^(F.T j).size) ≤ L*(a j*q)+q*n^(F.T j).size ∧
    L*(a j*q) ≤ L*(p j*n^(F.T j).size)+q*n^(F.T j).size) → F.Feasible p q

theorem uniform (q : Nat) :
    ∃ N, ∀ n≥N, ∀ p : I → Nat, (∀ j, p j ≤ 2*q) → F.Feasible p q → F.Fits p q q n := by
  classical
  apply finiteGrid (2*q) (fun p n => F.Feasible p q → F.Fits p q q n) _ F.indices F.covers
  intro p _
  by_cases h : F.Feasible p q
  · obtain ⟨N,g⟩:=h.2 q
    exact ⟨N,fun n e _ => g n e⟩
  · exact ⟨0,fun _ _ hp => False.elim (h hp)⟩

end Family
end GP

-- Scale
namespace GP
set_option maxHeartbeats 6000000
variable {n m r a c L q d s K D : Nat}

theorem diffPower (d : Nat) (e : n=m+r) :
    n^d ≤ m^d + d*r*n^(d-1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_sub_one,Nat.succ_mul,Nat.add_mul]
    rw [show n^d*n=n^d*m+n^d*r by rw [←Nat.mul_add,←e],Nat.mul_comm r (n^d)]
    cases d with
    | zero => simp
    | succ j =>
      have t:=Nat.mul_le_mul_right m ih
      rw [Nat.add_mul,Nat.succ_sub_one,Nat.mul_assoc _ (n^j) m] at t
      have g:=Nat.mul_le_mul_left ((j+1)*r) (Nat.mul_le_mul_left (n^j) (show m≤n by omega))
      rw [← Nat.pow_succ,Nat.succ_eq_add_one] at g
      omega

theorem loss (e : n=m+r) (h : 0<d) (b : 4*L*d*r≤n) :
    4*L*(n^d-m^d) ≤ n^d ∧ 4*L*r^d ≤ n^d := by
  have g : 4*L*(d*r*n^(d-1))≤n^d := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    have t:=Nat.mul_le_mul_right (n^(d-1)) b
    rwa [Nat.mul_comm n,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h] at t
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr (diffPower d e))) g,?_⟩
  apply Nat.le_trans _ g
  apply Nat.mul_le_mul_left
  have f:=Nat.mul_le_mul (Nat.mul_le_mul_right r (show 1≤d by omega))
    (Nat.pow_le_pow_left (show r≤n by omega) (d-1))
  rwa [Nat.one_mul,Nat.mul_comm r,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h] at f

def index (a c q m d : Nat) := (a-c)*q / m^d

theorem center (e : n=m+r) (h : 0<d) (b : 4*L*d*r≤n)
    (lo : n^d ≤ L*a) (hi : a≤n^d) (u : c≤r^d) (l : 0<L) (v : 2*L≤q) (pos : 0<m) :
    let p:=index a c q m d
    p≤2*q ∧ c≤a ∧
    L*(p*n^d) ≤ L*(a*q)+q*n^d ∧ L*(a*q) ≤ L*(p*n^d)+q*n^d := by
  let p:=index a c q m d
  let E:=n^d-m^d
  have eq : n^d=m^d+E := by
    have := Nat.pow_le_pow_left (show m≤n by omega) d
    unfold E;omega
  have mp:=Nat.pow_pos (n:=d) pos
  obtain ⟨U,V⟩:=loss e h b
  change 4*L*E ≤ n^d at U
  have W:=Nat.le_trans (Nat.mul_le_mul_left (4*L) u) V
  rw [Nat.mul_assoc] at U W
  have lc:= Nat.mul_le_mul_right c (show 1≤L by omega)
  have le:= Nat.mul_le_mul_right E (show 1≤L by omega)
  rw [Nat.one_mul] at lc le
  have ca : c≤a := Nat.le_of_mul_le_mul_left (by omega : L*c≤L*a) l
  have quo : p*m^d ≤ (a-c)*q ∧ (a-c)*q ≤ p*m^d+m^d := by
    have j:=Nat.mod_add_div ((a-c)*q) (m^d)
    have k:=Nat.mod_lt ((a-c)*q) mp
    unfold p index
    rw [Nat.mul_comm (m^d)] at j
    constructor
    · exact Nat.div_mul_le_self _ _
    · exact Nat.le_trans (Nat.le_of_eq j.symm) (by rw [Nat.add_comm];exact Nat.add_le_add_left (Nat.le_of_lt k) _)
  have expand : a*q=(a-c)*q+c*q := by rw [←Nat.add_mul,Nat.sub_add_cancel ca]
  have pb : p≤2*q := by
    apply Nat.le_of_mul_le_mul_left _ mp
    rw [Nat.mul_comm _ p,Nat.mul_comm _ (2*q)]
    have g:=Nat.mul_le_mul_right q (by omega : a≤2*m^d)
    rw [Nat.mul_right_comm 2] at g
    omega
  have pe : L*(p*E) ≤ q*n^d := by
    have t:=Nat.mul_le_mul_left q (by omega : 2*(L*E)≤n^d)
    have j:=Nat.mul_le_mul_right (L*E) pb
    rw [Nat.mul_left_comm q, ←Nat.mul_assoc 2] at t
    rw [Nat.mul_left_comm L]
    exact Nat.le_trans j t
  have aux : L*(c*q)+L*m^d ≤ q*n^d := by
    have t:=Nat.mul_le_mul_left q (by omega : 2*(L*c) ≤ n^d)
    have j:=Nat.mul_le_mul_right (n^d) v
    have z:=Nat.mul_le_mul_left L (show m^d ≤ n^d by omega)
    rw [Nat.mul_assoc] at j
    rw [Nat.mul_left_comm q] at t
    rw [← Nat.mul_assoc,Nat.mul_comm (L*c) q]
    omega
  have t:=Nat.mul_le_mul_left L quo.1
  have j:=Nat.mul_le_mul_left L quo.2
  rw [Nat.mul_add] at j
  have eq2 : L*(p*n^d)=L*(p*m^d)+L*(p*E) := by rw [←Nat.mul_add,←Nat.mul_add,←eq]
  change p≤2*q ∧ c≤a ∧ L*(p*n^d) ≤ L*(a*q)+q*n^d ∧ L*(a*q) ≤ L*(p*n^d)+q*n^d
  have eq3 : L*(a*q)=L*((a-c)*q)+L*(c*q) := by rw [expand,Nat.mul_add]
  exact ⟨pb,ca,by omega,by omega⟩

theorem fitIndex {y : Nat} (mp : 0<m) (qp : 0<q) (ca : c≤a)
    (budget : 2*m^d ≤ q*s^d)
    (fit : let p:=index a c q m d
           q*(y*q) ≤ q*(p*m^d)+q*m^d ∧ q*(p*m^d) ≤ q*(y*q)+q*m^d) :
    y+c≤a+s^d ∧ a≤y+c+s^d := by
  let p:=index a c q m d
  have g : y*q ≤ p*m^d+m^d := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add];exact fit.1) qp
  have h : p*m^d ≤ y*q+m^d := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add];exact fit.2) qp
  have u : p*m^d ≤ (a-c)*q := Nat.div_mul_le_self _ _
  have j:=Nat.mod_add_div ((a-c)*q) (m^d)
  rw [Nat.mul_comm (m^d)] at j
  change _+p*m^d=_ at j
  have z:=Nat.mod_lt ((a-c)*q) (Nat.pow_pos (n:=d) mp)
  have f : a*q=(a-c)*q+c*q := by rw [←Nat.add_mul,Nat.sub_add_cancel ca]
  have first : (a-c)*q ≤ m^d+p*m^d := Nat.le_trans (Nat.le_of_eq j.symm)
    (Nat.add_le_add_right (Nat.le_of_lt z) _)
  constructor <;> apply Nat.le_of_mul_le_mul_left _ qp <;>
    simp only [Nat.mul_add,Nat.mul_comm q y,Nat.mul_comm q c,Nat.mul_comm q a] <;> omega

theorem budget (pos : 0<D) (lower : 2*D≤n) (mn : m≤n) (b : d≤K)
    (q0 : 2*(2*D)^K≤q) : 2*m^d≤q*(n/D)^d := by
  have h:=Nat.mod_add_div n D
  have z:=Nat.mod_lt n pos
  have g : m≤(2*D)*(n/D) := by rw [Nat.mul_assoc];omega
  have r:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left g d)
  rw [Nat.mul_pow,←Nat.mul_assoc] at r
  exact Nat.le_trans r (Nat.mul_le_mul_right _ (Nat.le_trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) b)) q0))
end GP

-- Interior
namespace GP.Family
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {I : Type} (F : Family I)

/-- All lattice targets at a fixed positive interior margin, uniformly in the target. -/
theorem realization (L : Nat) (l : 0<L) :
    ∃ N : Nat, ∀ n≥N, ∀ a : I → Nat, F.Interior a n L →
      ∃ Z : Graph, Z.size=n ∧ ∀ j, (F.T j).count Z=a j := by
  obtain ⟨C,corr⟩:=F.exactTransfer
  obtain ⟨K,b⟩:=F.maximum F.indices
  have dk (j : I) : (F.T j).size≤K := b j (F.covers j)
  let D := 4*L*K*C+2*C+1
  let q := 2*(2*D)^K+2*L
  have dp : 0<D := by unfold D;omega
  have qp : 0<q := by unfold q;omega
  obtain ⟨N,net⟩:=F.uniform q
  refine ⟨2*D+2*N,?_⟩
  intro n hn a ha
  let s := n/D
  obtain ⟨X,r,h⟩:=corr s
  let m := n-X.size
  have ds : D*s ≤ n := Nat.mul_div_le n D
  have small : 2*X.size≤n := by
    have := Nat.mul_le_mul_right s (show 2*C≤D by unfold D;omega)
    rw [Nat.mul_assoc 2] at this
    omega
  have mp : 0<m := by unfold m;omega
  have e : n=m+X.size := by unfold m;omega
  have size (j : I) : 4*L*(F.T j).size*X.size≤n := by
    have h1:=Nat.mul_le_mul (Nat.mul_le_mul_left (4*L) (dk j)) r
    rw [← Nat.mul_assoc] at h1
    have h2:=Nat.mul_le_mul_right s (show 4*L*K*C≤D by unfold D;omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 ds)
  let p:=fun j => index (a j) ((F.T j).count X) q m (F.T j).size
  have u (j : I) := center e (show 0<(F.T j).size from F.model.positive j) (size j)
      (ha.1 j).1 (ha.1 j).2 ((F.T j).bounded X) l (show 2*L≤q by unfold q;omega) mp
  have hq : F.Feasible p q := ha.2 p q qp (fun j => (u j).2.2)
  obtain ⟨A,am,fit⟩:=net m (by omega) p (fun j => (u j).1) hq
  apply h n a
  refine ⟨A,by omega,?_⟩
  intro j
  have cost : 2*m^(F.T j).size≤q*s^(F.T j).size :=
    budget dp (by omega) (by omega) (dk j) (by unfold q;omega)
  exact fitIndex mp qp (u j).2.1 cost (fit j)

end GP.Family

-- Rate
namespace GP.Family
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {I : Type} (F : Family I)

/-- An approximation rate, separated from arithmetic correction. -/
def Rounding (B : Nat) :=
  ∀ (p : I → Nat) (q : Nat), F.Feasible p q →
    ∀ m : Nat, B*q ≤ m → F.Fits p q q m

theorem effective {K B : Nat} (dk : ∀ j, (F.T j).size ≤ K) (hp : 0<K)
    (rounds : F.Rounding B) :
    ∃ C : Nat, ∀ L : Nat, 0<L → ∀ n : Nat, C*L^K≤n →
    ∀ a : I → Nat, F.Interior a n L →
      ∃ Z : Graph, Z.size=n ∧ ∀ j, (F.T j).count Z=a j := by
  obtain ⟨C,corr⟩:=F.exactTransfer
  let D := 4*K*C+2*C+1
  let Q := 2*(2*D)^K+2
  have dp : 0<D := by unfold D;omega
  refine ⟨2*D+2*(B*Q),?_⟩
  intro L l n hn a ha
  have ll : L≤L^K := by simpa using Nat.pow_le_pow_right l (show 1≤K from hp)
  let d:=D*L
  let q:=Q*L^K
  have dd : 0<d := Nat.mul_pos dp l
  have qmin : q=2*(2*d)^K+2*L^K := by
    unfold q Q d
    rw [Nat.add_mul,←Nat.mul_assoc 2 D, Nat.mul_pow (2*D) L,Nat.mul_assoc]
  have qp : 0<q := by omega
  have nmin : 2*d+2*(B*q)≤n := by
    rw [Nat.add_mul,Nat.mul_assoc 2 (B*Q),Nat.mul_assoc B Q] at hn
    have := Nat.mul_le_mul_left (2*D) ll
    rw [Nat.mul_assoc 2 D L] at this
    exact Nat.le_trans (Nat.add_le_add_right this _) hn
  let s := n/d
  obtain ⟨X,r,h⟩:=corr s
  let m := n-X.size
  have ds : d*s ≤ n := Nat.mul_div_le n d
  have dim : 4*L*K*C ≤ d ∧ 2*C≤d := by
    have g:=Nat.mul_le_mul_left D (show 1≤L from l)
    rw [Nat.mul_one] at g
    have j:=Nat.mul_le_mul_right L (show 4*K*C≤D by unfold D;omega)
    have e : 4*L*K*C=4*K*C*L := by simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    rw [e];exact ⟨j,Nat.le_trans (by unfold D;omega) g⟩
  have small : 2*X.size≤n := by
    have := Nat.mul_le_mul_right s dim.2
    rw [Nat.mul_assoc 2] at this
    omega
  have mp : 0<m := by unfold m;omega
  have e : n=m+X.size := by unfold m;omega
  have size (j : I) : 4*L*(F.T j).size*X.size≤n := by
    have h1:=Nat.mul_le_mul (Nat.mul_le_mul_left (4*L) (dk j)) r
    rw [← Nat.mul_assoc] at h1
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right s dim.1) ds)
  let p:=fun j => index (a j) ((F.T j).count X) q m (F.T j).size
  have u (j : I) := center e (show 0<(F.T j).size from F.model.positive j) (size j)
      (ha.1 j).1 (ha.1 j).2 ((F.T j).bounded X) l (show 2*L≤q by omega) mp
  have hq : F.Feasible p q := ha.2 p q qp (fun j => (u j).2.2)
  obtain ⟨A,am,fit⟩:=rounds p q hq m (by omega)
  apply h n a
  refine ⟨A,by omega,?_⟩
  intro j
  have cost : 2*m^(F.T j).size≤q*s^(F.T j).size :=
    budget dd (by omega) (by omega) (dk j) (by omega)
  exact fitIndex mp qp (u j).2.1 cost (fit j)

end GP.Family

-- Cases
namespace GP.Graph
set_option maxHeartbeats 8000000
def complete : Relation where
  edge a b := decide (a≠b)
  sym a b := by simp [ne_comm]
  irr a := by simp

def pair : Graph := ⟨complete,[0,1]⟩
def triangle : Graph := ⟨complete,[0,1,2]⟩
def path : Graph := ⟨complete,[0,0,1]⟩
def dots : Graph := ⟨complete,[0,0]⟩

theorem pairConnected : pair.Connected := by
  intro A B l r
  rintro ⟨v,p,e⟩
  have u:=p.length_eq
  have z:=congrArg List.length e
  simp [join,table] at z
  have perm : v.Perm [0,1] := p
  have m : (0:Nat)∈v := perm.mem_iff.mpr (by simp)
  have n : (1:Nat)∈v := perm.mem_iff.mpr (by simp)
  have h : v=[0,1] ∨ v=[1,0] := by
    change v.length=2 at u
    cases v with
    | nil => simp at u
    | cons a v =>
      cases v with
      | nil => simp at u
      | cons b v =>
        have d : v=[] := by simp at u;exact u
        subst v
        simp at m n
        rcases m with m|m <;> rcases n with n|n <;> simp_all <;> omega
  change 0<A.w.length at l
  change 0<B.w.length at r
  obtain ⟨a,ae⟩ : ∃ a,A.w=[a] := by
    cases q : A.w with
    | nil => simp [q] at l
    | cons a w =>
      rw [q] at z
      have wl : w=[] := by simp at z;change v.length=2 at u;apply List.eq_nil_of_length_eq_zero;omega
      exact ⟨a,by rw [wl]⟩
  obtain ⟨b,be⟩ : ∃ b,B.w=[b] := by
    cases q : B.w with
    | nil => simp [q] at r
    | cons b w =>
      rw [q,ae] at z
      have wl : w=[] := by simp at z;change v.length=2 at u;apply List.eq_nil_of_length_eq_zero;omega
      exact ⟨b,by rw [wl]⟩
  have diff : (2*b+1)%2=1 := by omega
  rcases h with h|h <;> simp [h,pair,table,join,complete,ae,be,sep,left,right,diff] at e

theorem dotsNotConnected : ¬dots.Connected := by
  intro h
  let one : Graph := ⟨complete,[0]⟩
  exact h one one (by exact Nat.zero_lt_succ 0) (by exact Nat.zero_lt_succ 0) ⟨[0,0],List.Perm.refl _,rfl⟩

def edges : Family Unit where
  T _ := pair
  big _ := Nat.le_refl 2
  connected _ := pairConnected
  different _ _ _ := Subsingleton.elim _ _
  indices := [()]
  covers _ := by simp

theorem edgeExample (L : Nat) (l : 0<L) :
    ∃ N : Nat, ∀ n≥N, ∀ a : Unit → Nat, edges.Interior a n L →
      ∃ Z : Graph, Z.size=n ∧ pair.count Z=a () := by
  obtain ⟨N,g⟩:=edges.realization L l
  refine ⟨N,?_⟩
  intro n e a x
  obtain ⟨Z,b,h⟩:=g n e a x
  exact ⟨Z,b,h ()⟩
end GP.Graph

-- Stretch
namespace GP
set_option maxHeartbeats 6000000
abbrev Pick := Word → Nat
def sub : Word → Pick → Word → Nat
  | [],f,x => f x
  | a::w,f,x => sub w f x + sub w f (x++[a])

theorem intSub (w : Word) (f : Pick) (x : Word) :
    (sub w f x:Int)=sumSub w (fun z => (f z:Int)) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [sub,sumSub,Int.ofNat_add,ih,ih]

def ExactAt (f : Pick) (x : Word) (d : Nat) :=
   ∀ z : Word, z.length≠x.length+d → f z=0

theorem nextAt {d a : Nat} {f : Pick} {x : Word} (h : ExactAt f x (d+1)) :
    ExactAt f (x++[a]) d := by
  intro z hz; apply h; simp at hz;omega

theorem subBound (w : Word) {f : Pick} {x : Word} {d : Nat}
    (b : ∀ z, f z≤1) (p : ExactAt f x d) :
    sub w f x ≤ w.length^d := by
  apply Int.ofNat_le.mp
  rw [intSub]
  exact countBound w x _ d (by intro z;have := b z;omega)
    (by intro z h;rw [p z h]; rfl)

theorem subSame (w : Word) {f : Pick} {x : Word} (h : ExactAt f x 0) :
    sub w f x=f x := by
  apply Int.ofNat_inj.mp
  rw [intSub,constantZero _ _ _ (by intro z hz;rw [h z (by omega)];rfl)]

def blow (t : Nat) : Word → Word
  | [] => []
  | a::w => List.replicate t a ++ blow t w

theorem blowLen (t : Nat) (w : Word) : (blow t w).length=t*w.length := by
  induction w with
  | nil => simp [blow]
  | cons a w ih =>
    rw [blow,List.length_append,List.length_replicate,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def more (a t : Nat) (w : Word) := List.replicate t a ++ w
theorem moreStep (a t : Nat) (w : Word) (f : Pick) (x : Word) :
    sub (more a (t+1) w) f x=sub (more a t w) f x+sub (more a t w) f (x++[a]) := by
  simp only [more,List.replicate_succ]
  rfl

theorem moreBound (a t : Nat) (w : Word) {f : Pick} {x : Word} {d : Nat}
    (b : ∀ z, f z≤1) (p : ExactAt f x (d+1)) (B : Nat) (e : t+w.length≤B) :
    sub w f x ≤ sub (more a t w) f x ∧ sub (more a t w) f x ≤ sub w f x + t*B^d := by
  induction t with
  | zero => simp [more]
  | succ t ih =>
    have u:=ih (by omega)
    have h:=subBound (more a t w) b (nextAt (a:=a) p)
    have g:=Nat.pow_le_pow_left (show (more a t w).length≤B by simp [more];omega) d
    rw [moreStep,Nat.succ_mul];omega

theorem moreOne (a t : Nat) (w : Word) {f : Pick} {x : Word} (p : ExactAt f x 1) :
    sub (more a t w) f x = sub w f x+t*sub w f (x++[a]) := by
  induction t with
  | zero => simp [more]
  | succ t ih =>
    rw [moreStep,ih,subSame _ (nextAt p),subSame (more a t w) (nextAt p),Nat.succ_mul];omega

theorem moreMany (a t : Nat) (w : Word) {f : Pick} {x : Word} {d : Nat}
    (b : ∀ z, f z≤1) (p : ExactAt f x (d+2)) (B : Nat) (e : t+w.length≤B) :
    sub w f x+t*sub w f (x++[a]) ≤ sub (more a t w) f x ∧
    sub (more a t w) f x ≤ sub w f x+t*sub w f (x++[a])+t*t*B^d := by
  induction t with
  | zero => simp [more]
  | succ t ih =>
    have u:=ih (by omega)
    have v:=moreBound a t w b (nextAt (a:=a) p) B (by omega)
    rw [moreStep,Nat.succ_mul t (sub _ _ _),Nat.succ_mul t (t+1),Nat.mul_succ,Nat.add_mul,Nat.add_mul]
    omega
end GP

-- Clones
namespace GP
set_option maxHeartbeats 6000000

def extra : Nat → Nat → Nat
 | 0,_ => 0
 | 1,_ => 0
 | d+2,n => (d+2)*n^(d+1)

theorem extraBound (d n : Nat) : extra (d+1) n ≤ (d+1)*n^d := by
  cases d <;> simp [extra]

theorem extraStep (d n : Nat) :
    extra (d+2) n+extra (d+1) n+(n+1)^d ≤ extra (d+2) (n+1) := by
  have g : n^(d+1)+(n+1)^d ≤ (n+1)^(d+1) := by
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) d)) _
  have j:=Nat.mul_le_mul_left (d+2) g
  have b:=Nat.le_trans (extraBound d n)
    (Nat.mul_le_mul_left (d+1) (Nat.pow_le_pow_left (Nat.le_succ n) d))
  rw [Nat.mul_add,Nat.succ_mul (d+1) ((n+1)^d)] at j
  rw [extra,extra]
  rw [Nat.succ_eq_add_one] at b
  omega

theorem subBlow (t : Nat) (w : Word) (f : Pick) (x : Word) (d : Nat)
    (b : ∀ z, f z≤1) (p : ExactAt f x d) :
    t^d*sub w f x ≤ sub (blow t w) f x ∧
    sub (blow t w) f x ≤ t^d*(sub w f x+extra d w.length) := by
  induction w generalizing d x with
  | nil =>
    cases d with
    | zero => simp [blow,sub,extra]
    | succ d => simp [blow,sub,p x (by omega)]
  | cons a w ih =>
    cases d with
    | zero => rw [subSame _ p,subSame _ p];simp [extra]
    | succ d =>
      have u:=ih x (d+1) p
      have v:=ih (x++[a]) d (nextAt p)
      change _ ≤ sub (more a t (blow t w)) f x ∧ sub (more a t (blow t w)) f x ≤ _
      rw [sub,List.length_cons]
      cases d with
      | zero =>
        rw [moreOne _ _ _ p]
        have eq : sub (blow t w) f (x++[a])=sub w f (x++[a]) := by
          rw [subSame _ (nextAt p),subSame w (nextAt p)]
        rw [eq]
        simp only [Nat.zero_add,extra,Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.add_zero,Nat.mul_add] at u ⊢
        omega
      | succ d =>
        obtain ⟨r,l⟩:=moreMany a t (blow t w) b p (t*(w.length+1))
          (by rw [blowLen,Nat.mul_succ,Nat.add_comm];exact Nat.le_refl _)
        have i:=Nat.mul_le_mul_left t v.1
        have j:=Nat.mul_le_mul_left t v.2
        rw [←Nat.mul_assoc,Nat.mul_comm t (t^_),←Nat.pow_succ,Nat.succ_eq_add_one] at i j
        have z : t*t*(t*(w.length+1))^d=t^(d+2)*(w.length+1)^d := by
          rw [Nat.mul_pow,←Nat.mul_assoc,Nat.pow_succ,Nat.pow_succ]
          simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
        rw [z] at l
        have h:=Nat.mul_le_mul_left (t^(d+2)) (extraStep d w.length)
        rw [show d+2=d+1+1 from rfl] at h l
        simp only [Nat.mul_add,Nat.succ_eq_add_one] at h j u i ⊢
        omega

namespace Graph
def clone (A : Graph) (t : Nat) : Graph := ⟨A.rel,blow t A.w⟩
theorem cloneLen (A : Graph) (t : Nat) : (A.clone t).size=t*A.size := blowLen _ _
theorem cloneCount (T A : Graph) (t : Nat) :
    t^T.size*T.count A ≤ T.count (A.clone t) ∧
    T.count (A.clone t) ≤ t^T.size*(T.count A + extra T.size A.size) := by
  let f := fun w => (T.hit A.rel w).toNat
  have eq (w : Word) : ((f w):Int)=T.hit A.rel w := by
    apply Int.toNat_of_nonneg
    unfold hit;split <;> decide
  have same (w : Word) : T.count ⟨A.rel,w⟩=sub w f [] := by
    apply Int.ofNat_inj.mp
    rw [Graph.eval,intSub]
    simp only [eq]
  have z:=subBlow t A.w f [] T.size
    (by intro w;unfold f hit;split <;> decide)
    (by intro w h;unfold f;rw [miss _ _ _ (by simpa using h)];rfl)
  rw [←same,←same] at z
  exact z

end Graph
end GP

-- Limits
namespace GP
set_option maxHeartbeats 6000000

theorem errorAbsorb {d h L : Nat} (hd : 0<d) (lo : 4*L*d ≤ h) :
    4*L*extra d h ≤ h^d := by
  cases d with
  | zero => omega
  | succ j =>
    have t:=Nat.mul_le_mul_left (4*L) (extraBound j h)
    rw [←Nat.mul_assoc] at t
    rw [Nat.pow_succ,Nat.mul_comm (h^j)]
    exact Nat.le_trans t (Nat.mul_le_mul_right _ lo)

theorem inflate {u w b p q e T L : Nat}
    (l : 0<L) (b0 : 0<b) (hi : u≤b)
    (low : 4*L*(u*q) ≤ 4*L*(p*b)+q*b)
    (up : 4*L*(p*b) ≤ 4*L*(u*q)+q*b)
    (err : 4*L*e≤b) (j : T*u≤w) (k : w≤T*(u+e)) :
    p≤2*q ∧
    4*L*(w*q) ≤ 4*L*(p*(T*b))+2*(q*(T*b)) ∧
    4*L*(p*(T*b)) ≤ 4*L*(w*q)+q*(T*b) := by
  have cap : p≤2*q := by
    have r:=Nat.mul_le_mul_left (4*L) (Nat.mul_le_mul_right q hi)
    rw [Nat.mul_comm b q] at r
    have s:=Nat.mul_le_mul_right (q*b) (show 1≤4*L by omega)
    rw [Nat.one_mul] at s
    apply Nat.le_of_mul_le_mul_left (c:=4*L) _ (by omega)
    apply Nat.le_of_mul_le_mul_left (c:=b) _ b0
    rw [Nat.mul_left_comm b,Nat.mul_left_comm b (4*L),Nat.mul_comm b p,Nat.mul_comm b (2*q),
      Nat.mul_assoc 2,Nat.mul_left_comm (4*L) 2]
    omega
  have et:=Nat.mul_le_mul_right q err
  rw [Nat.mul_assoc,Nat.mul_comm b q] at et
  have g : 4*L*((u+e)*q)≤4*L*(p*b)+2*(q*b) := by rw [Nat.add_mul,Nat.mul_add];omega
  have f (x y : Nat) : T*(4*L*(x*y))=4*L*(x*(T*y)) := by
    rw [Nat.mul_left_comm T,Nat.mul_left_comm T x]
  have z (x : Nat) : T*(4*L*(x*q))=4*L*(T*x*q) := by
    rw [Nat.mul_left_comm T,←Nat.mul_assoc T]
  have r:=Nat.mul_le_mul_left T g
  have s:=Nat.mul_le_mul_left T up
  rw [Nat.mul_add,z,f p,Nat.mul_left_comm T 2,Nat.mul_left_comm T q] at r
  rw [Nat.mul_add,f p,z,Nat.mul_left_comm T q] at s
  exact ⟨cap, Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q k)) r,
    Nat.le_trans s (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q j)) _)⟩

theorem topUp {n m L r d p q w : Nat} (e : n=m+r) (h : 0<d) (b : 4*L*d*r≤n)
    (u : p≤2*q)
    (v : 4*L*(w*q) ≤ 4*L*(p*m^d)+2*(q*m^d))
    (z : 4*L*(p*m^d) ≤ 4*L*(w*q)+q*m^d) :
    L*(w*q) ≤ L*(p*n^d)+q*n^d ∧ L*(p*n^d) ≤ L*(w*q)+q*n^d := by
  have mn:=Nat.pow_le_pow_left (show m≤n by omega) d
  have lo:=Nat.mul_le_mul_left q mn
  have g:=Nat.mul_le_mul u (loss e h b).1
  rw [Nat.mul_left_comm p,Nat.mul_assoc 2 q] at g
  have eq : p*n^d=p*m^d+p*(n^d-m^d) := by rw [←Nat.mul_add,Nat.add_sub_of_le mn]
  rw [Nat.mul_assoc 4 L] at g
  rw [Nat.mul_assoc 4 L,Nat.mul_assoc 4 L] at v z
  rw [eq,Nat.mul_add L];omega

namespace Family
variable {I : Type} (F : Family I)
def pad : Nat → Graph
  | 0 => Graph.empty
  | r+1 => Graph.join (pad r) ⟨Graph.empty.rel,[0]⟩
theorem padLen (r : Nat) : (pad r).size=r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pad];simp [Graph.size,Graph.join,Graph.size] at ih ⊢
    exact ih
theorem padCount (j : I) (r : Nat) : (F.T j).count (pad r)=0 := by
  have z (A : Graph) (small : A.size≤1) : (F.T j).count A=0 := by
    have h:=F.big j
    have w : ∀ v : Word, v.length≤1 → (F.T j).hit A.rel v=0 :=
      fun v b => Graph.miss _ _ _ (by omega)
    unfold Graph.count
    change List.length A.w≤1 at small
    cases e : A.w with
    | nil => rw [sumSub,w _ (by decide)];rfl
    | cons a l =>
      rw [e,List.length_cons] at small
      rw [List.eq_nil_of_length_eq_zero (by omega : l.length=0),sumSub,sumSub,sumSub,w _ (by simp),w _ (by simp)]
      rfl
  induction r with
  | zero => exact z _ (by decide)
  | succ r ih =>
    rw [pad,Graph.additive _ (F.connected j) (F.model.positive j),ih,z ⟨Graph.empty.rel,[0]⟩ (Nat.le_refl 1)]

end Family
end GP

-- Subsequence
namespace GP.Family
set_option maxHeartbeats 6000000
variable {I : Type} (F : Family I)
def LimitPoint (p : I → Nat) (q : Nat) :=
  0<q ∧ ∀ L M : Nat, ∃ n≥M, F.Fits p q L n

theorem interpolate (p : I → Nat) (q : Nat) (h : F.LimitPoint p q) :
    F.Feasible p q := by
  obtain ⟨K,b⟩:=F.maximum F.indices
  have dk (j : I) : (F.T j).size≤K := b j (F.covers j)
  refine ⟨h.1,?_⟩
  intro L
  by_cases zero : L=0
  · subst L
    exact ⟨0,fun n _ => ⟨pad n,padLen n,by simp⟩⟩
  have l : 0<L := by omega
  obtain ⟨m,large,A,e,fit⟩:=h.2 (4*L) (4*L*K+1)
  have mp : 0<m := by omega
  refine ⟨4*L*K*m,?_⟩
  intro n hn
  let t:=n/m
  let r:=n%m
  have s : n=t*m+r := by rw [Nat.add_comm,Nat.mul_comm t];exact (Nat.mod_add_div n m).symm
  have len : (A.clone t).size=t*m := by rw [Graph.cloneLen,e]
  refine ⟨(A.clone t).join (pad r),?_,?_⟩
  · have u : ∀ X Y : Graph, (X.join Y).size=X.size+Y.size := F.model.weight
    rw [u,len,padLen,s]
  intro j
  rw [Graph.additive _ (F.connected j) (F.model.positive j),F.padCount,Nat.add_zero]
  let d:=(F.T j).size
  have d0 : 0<d := F.model.positive j
  have d1:=Nat.mul_le_mul_left (4*L) (dk j)
  have cl:=(F.T j).cloneCount A t
  rw [e] at cl
  have u:=(F.T j).bounded A
  rw [e] at u
  have er:=errorAbsorb d0 (show 4*L*d ≤ m from Nat.le_trans d1 (by omega))
  obtain ⟨cap,g,z⟩:=inflate l (Nat.pow_pos mp) u (fit j).1 (fit j).2 er cl.1 cl.2
  have low := Nat.le_trans (Nat.mul_le_mul d1 (Nat.le_of_lt (Nat.mod_lt n mp))) hn
  rw [←Nat.mul_pow] at g z
  exact topUp s d0 low cap g z

theorem iffLimit (p : I → Nat) (q : Nat) : F.Feasible p q ↔ F.LimitPoint p q := by
  refine ⟨?_,F.interpolate p q⟩
  intro h
  refine ⟨h.1,?_⟩
  intro L M
  obtain ⟨N,g⟩:=h.2 L
  exact ⟨N+M,by omega,g _ (by omega)⟩

def Inside (a : I → Nat) (n L : Nat) :=
  (∀ j, n^(F.T j).size ≤ L*a j ∧ a j ≤ n^(F.T j).size) ∧
  ∀ (p : I → Nat) (q : Nat), 0<q → (∀ j,
    L*(p j*n^(F.T j).size) ≤ L*(a j*q)+q*n^(F.T j).size ∧
    L*(a j*q) ≤ L*(p j*n^(F.T j).size)+q*n^(F.T j).size) → F.LimitPoint p q

theorem lattice (L : Nat) (l : 0<L) :
    ∃ N : Nat, ∀ n≥N, ∀ a : I → Nat, F.Inside a n L →
      ∃ Z : Graph, Z.size=n ∧ ∀ j, (F.T j).count Z=a j := by
  obtain ⟨N,g⟩:=F.realization L l
  exact ⟨N,fun n e a v => g n e a ⟨v.1,fun p q h w => F.interpolate p q (v.2 p q h w)⟩⟩

end GP.Family

-- Cube
namespace GP
set_option maxHeartbeats 6000000

theorem recurs {I : Type} (l : List I) (all : ∀ i, i∈l) (q : Nat)
    (R : Nat → (I → Nat) → Prop)
    (g : ∀ t, ∃ p, (∀ j, p j ≤ q) ∧ R t p) :
    ∃ p : I → Nat, ∀ N, ∃ t≥N, R t p := by
  classical
  apply Classical.byContradiction
  intro h
  have k (p : I → Nat) (_ : ∀ j, p j≤q) : ∃ N, ∀ t≥N, ¬R t p := by
    apply Classical.byContradiction
    intro e
    apply h
    refine ⟨p,?_⟩
    intro N
    apply Classical.byContradiction
    intro z
    exact e ⟨N,fun t a r => z ⟨t,a,r⟩⟩
  obtain ⟨N,v⟩:=finiteGrid q (fun p t => ¬R t p) k l all
  obtain ⟨p,u,w⟩:=g N
  exact v N (Nat.le_refl _) p u w

variable {m q p b h x y : Nat}
def Band (m q p b h : Nat) :=
  1≤p ∧ p≤q ∧ m≤q*h ∧ (b+h)*q ≤ p*m ∧ p*m ≤ (b+2*h)*q

theorem band (pos : 0<m) (hs : m≤q*h) (t : b+2*h ≤ m) :
    Band m q ((b+2*h)*q / m) b h := by
  let p := (b+2*h)*q / m
  have u : p*m≤(b+2*h)*q := Nat.div_mul_le_self _ _
  have g : (b+2*h)*q ≤ p*m+m := by
    have r:=Nat.mod_add_div ((b+2*h)*q) m
    rw [Nat.mul_comm m] at r
    rw [Nat.add_comm (p*m)]
    exact Nat.le_trans (Nat.le_of_eq r.symm)
      (Nat.add_le_add_right (Nat.le_of_lt (Nat.mod_lt _ pos)) _)
  have f : (b+h)*q ≤ p*m := by
    rw [Nat.add_mul,Nat.mul_comm h]
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm h q] at g
    omega
  have a : m≤p*m := by
    rw [Nat.add_mul,Nat.mul_comm h] at f
    omega
  have z : p*m≤q*m := by
    rw [Nat.mul_comm q m]
    exact Nat.le_trans u (Nat.mul_le_mul_right q t)
  refine ⟨?_,?_,hs,f,u⟩
  · change 1≤p
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_one,Nat.mul_comm];exact a
  · change p≤q
    apply Nat.le_of_mul_le_mul_left _ pos
    rwa [Nat.mul_comm m p,Nat.mul_comm m q]

theorem bandTransfer (g : Band m q p b h) (qp : 0<q)
    (a : x*q≤p*y+y) (c : p*y≤x*q+y) :
    b*y≤x*m ∧ x*m≤(b+3*h)*y := by
  obtain ⟨_,_,u,v,w⟩:=g
  have r:=Nat.mul_le_mul_right m a
  have t:=Nat.mul_le_mul_right m c
  rw [Nat.add_mul,Nat.mul_right_comm x,Nat.mul_right_comm p] at r
  rw [Nat.add_mul,Nat.mul_right_comm p,Nat.mul_right_comm x] at t
  have l:=Nat.mul_le_mul_left y u
  rw [Nat.mul_comm q h,←Nat.mul_assoc,Nat.mul_comm y h] at l
  have low:=Nat.mul_le_mul_right y v
  have hi:=Nat.mul_le_mul_right y w
  rw [Nat.mul_right_comm (b+h),Nat.add_mul,Nat.add_mul] at low
  rw [Nat.mul_right_comm (b+2*h),Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc 2] at hi
  constructor <;> apply Nat.le_of_mul_le_mul_left _ qp
  · rw [Nat.mul_comm q,Nat.mul_comm q];omega
  · rw [Nat.mul_comm q,Nat.mul_comm q,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 3];omega

end GP

-- Open set
namespace GP
set_option maxHeartbeats 6000000

theorem floorFit {u b h y L m : Nat} (yp : 0<y) (l : L≤m)
    (lo : b*y≤u*m) (hi : u*m≤(b+3*h)*y) :
    let a:=u*m/y
    b≤a ∧ a≤b+3*h ∧ L*(a*y) ≤ L*(u*m)+y*m ∧ L*(u*m) ≤ L*(a*y)+y*m := by
  let a:=u*m/y
  have v : a*y ≤ u*m := Nat.div_mul_le_self _ _
  have g : u*m ≤ a*y+y := by
    have r:=Nat.mod_add_div (u*m) y
    rw [Nat.mul_comm y] at r
    rw [Nat.add_comm (a*y)]
    exact Nat.le_trans (Nat.le_of_eq r.symm)
      (Nat.add_le_add_right (Nat.le_of_lt (Nat.mod_lt _ yp)) _)
  have f:=Nat.mul_le_mul_left L v
  have z:=Nat.mul_le_mul_left L g
  rw [Nat.mul_add,Nat.mul_comm L y] at z
  have :=Nat.mul_le_mul_left y l
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le yp).mpr;exact lo
  · apply Nat.le_of_mul_le_mul_left _ yp
    rw [Nat.mul_comm y,Nat.mul_comm y];exact Nat.le_trans v hi
  · exact Nat.le_trans f (Nat.le_add_right _ _)
  · exact Nat.le_trans z (Nat.add_le_add_left this _)

namespace Family
variable {I : Type} (F : Family I)
def Layer (t q : Nat) (p : I → Nat) :=
  ∃ (s n : Nat) (b : I → Nat), t<n ∧
   (∀ i, Band (n^(F.T i).size) q (p i) (b i) (s^(F.T i).size)) ∧
   ∀ a : I → Nat, (∀ i, b i≤a i ∧ a i≤b i+3*s^(F.T i).size) →
    ∃ G : Graph, G.size=n ∧ ∀ i, (F.T i).count G=a i

theorem layers :
    ∃ q : Nat, 0<q ∧ ∃ p : I → Nat, ∀ N, ∃ t≥N, F.Layer t q p := by
  obtain ⟨C,g⟩:=F.box
  obtain ⟨K,b⟩:=F.maximum F.indices
  let A:=C*4+1
  let q:=A^K
  have ap : 0<A := by unfold A;omega
  refine ⟨q,Nat.pow_pos ap,?_⟩
  apply recurs F.indices F.covers
  intro t
  let s:=t+1
  let n:=A*s
  have sn : t<n := by
    unfold n A
    rw [Nat.add_mul,Nat.one_mul];unfold s;omega
  obtain ⟨X,r,h⟩:=g (4*s)
  let c:=fun i => (F.T i).count X
  have sz : X.size≤n := by
    change X.size ≤ C*(4*s) at r
    unfold n A;rw [Nat.add_mul,Nat.mul_assoc];omega
  have full (a : I → Nat) (ha : ∀ i, c i≤a i ∧ a i≤c i+3*s^(F.T i).size) :
      ∃ G : Graph, G.size=n ∧ ∀ i, (F.T i).count G=a i := by
    let u:=fun j=>a j-c j
    have z (i : I) : u i ≤ (4*s)^F.model.d i := by
      have j:=Nat.pow_le_pow_right (by decide : 0<4) (F.model.positive i)
      rw [Nat.pow_one] at j
      rw [Nat.mul_pow]
      apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 3≤4^F.model.d i by omega))
      change a i-c i ≤ 3*s^(F.T i).size
      have :=ha i;omega
    obtain ⟨Y,f,v⟩:=h u z (by simp)
    change Y.size=X.size at f
    refine ⟨Y.join (pad (n-X.size)),?_,?_⟩
    · have ad : ∀ U V : Graph, (U.join V).size=U.size+V.size := F.model.weight
      rw [ad,padLen,f];omega
    intro i
    rw [Graph.additive _ (F.connected i) (F.model.positive i),padCount,Nat.add_zero]
    have w : (F.T i).count Y=c i+(a i-c i) := v i
    have :=ha i;omega
  let v:=fun i => c i+2*s^(F.T i).size
  obtain ⟨G,f,u⟩:=full v (by intro i;unfold v;omega)
  let p:=fun i => (v i)*q/(n^(F.T i).size)
  have z (i : I) : Band (n^(F.T i).size) q (p i) (c i) (s^(F.T i).size) := by
    apply band (Nat.pow_pos (by omega))
    · unfold n q;rw [Nat.mul_pow]
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right ap (b i (F.covers i))
    · have t1:=(F.T i).bounded G
      rw [u,f] at t1
      exact t1
  exact ⟨p,fun j => (z j).2.1,s,n,c,sn,z,full⟩

theorem rationalCube :
    ∃ q : Nat, 0<q ∧ ∃ p : I → Nat, (∀ i, 1≤p i ∧ p i≤q) ∧
    ∀ x : I → Nat, ∀ y : Nat, 0<y →
      (∀ i, x i*q ≤ p i*y+y ∧ p i*y ≤ x i*q+y) → F.LimitPoint x y := by
  obtain ⟨q,qp,p,h⟩:=F.layers
  obtain ⟨_,_,_,_,_,_,a,_⟩:=h 0
  refine ⟨q,qp,p,fun i => ⟨(a i).1,(a i).2.1⟩,?_⟩
  intro x y yp ok
  refine ⟨yp,?_⟩
  intro L N
  obtain ⟨t,tb,s,n,b,tn,band,full⟩:=h (L+N)
  let v:=fun i => x i*n^(F.T i).size/y
  have w (i : I) := bandTransfer (band i) qp (ok i).1 (ok i).2
  have j (i : I) : L≤n^(F.T i).size := by
    have z:=Nat.pow_le_pow_right (by omega : 0<n) (F.model.positive i)
    rw [Nat.pow_one] at z
    exact Nat.le_trans (by omega : L≤n) z
  have r (i : I) := floorFit yp (j i) (w i).1 (w i).2
  obtain ⟨G,e,z⟩:=full v (fun i => ⟨(r i).1,(r i).2.1⟩)
  refine ⟨n,by omega,G,e,?_⟩
  intro i
  rw [z]
  exact (r i).2.2
end Family
end GP

-- Witness
namespace GP
set_option maxHeartbeats 6000000

theorem cancelCube {q p a u v m : Nat} (e : q*a=p*m) (pos : 0<m)
    (l : q*(u*m)≤q*(a*v)+v*m) (r : q*(a*v)≤q*(u*m)+v*m) :
    u*q≤p*v+v ∧ p*v≤u*q+v := by
  rw [←Nat.mul_assoc q a,e] at l r
  constructor <;> apply Nat.le_of_mul_le_mul_left _ pos <;>
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at * <;> omega

namespace Family
variable {I : Type} (F : Family I)
theorem nonvacuous :
    ∃ L : Nat, 0<L ∧ ∀ M : Nat, ∃ n≥M, ∃ a : I → Nat,
      F.Inside a n L ∧ ∃ G : Graph, G.size=n ∧ ∀ i, (F.T i).count G=a i := by
  obtain ⟨q,qp,p,h,ok⟩:=F.rationalCube
  obtain ⟨N,g⟩:=F.lattice q qp
  refine ⟨q,qp,?_⟩
  intro M
  let t:=N+M+1
  let n:=q*t
  have large : t≤n := by simpa [n] using Nat.mul_le_mul_right t (show 1≤q from qp)
  have size : 0<n ∧ M≤n ∧ N≤n := by unfold t at large;omega
  let a:=fun i => p i * (t*n^((F.T i).size-1))
  have eq (i : I) : q*a i=p i*n^(F.T i).size := by
    have d : 1≤(F.T i).size:=F.model.positive i
    unfold a
    rw [Nat.mul_left_comm q,←Nat.mul_assoc q]
    change p i*(n*n^((F.T i).size-1))=_
    rw [Nat.mul_comm n,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel d]
  have inside : F.Inside a n q := by
    constructor
    · intro i
      rw [eq]
      have z:=Nat.mul_le_mul_right (n^(F.T i).size) (h i).1
      rw [Nat.one_mul] at z
      refine ⟨z,Nat.le_of_mul_le_mul_left ?_ qp⟩
      rw [eq]
      exact Nat.mul_le_mul_right _ (h i).2
    intro x y yp w
    apply ok x y yp
    exact fun i => cancelCube (eq i) (Nat.pow_pos size.1) (w i).1 (w i).2
  exact ⟨n,size.2.1,a,inside,g n size.2.2 a inside⟩
end Family
end GP
#print axioms GP.Model.tickAdd
#print axioms GP.Model.zeroDial
#print axioms GP.Model.shrink
#print axioms GP.Model.widen
#print axioms GP.Model.many
#print axioms GP.Model.dial
#print axioms GP.Model.gather
#print axioms GP.Model.mask
#print axioms GP.Model.isolate
#print axioms GP.Model.reservoir
#print axioms GP.Model.absorb
#print axioms GP.Model.transfer
#print axioms GP.sumCat
#print axioms GP.sumDiff
#print axioms GP.sumZero
#print axioms GP.first
#print axioms GP.leading
#print axioms GP.reindex
#print axioms GP.constantZero
#print axioms GP.punctured
#print axioms GP.extend
#print axioms GP.nonneg
#print axioms GP.oneMore
#print axioms GP.countBound
#print axioms GP.tabMap
#print axioms GP.tabL
#print axioms GP.tabR
#print axioms GP.Graph.self
#print axioms GP.Graph.isoLength
#print axioms GP.Graph.miss
#print axioms GP.Graph.single
#print axioms GP.Graph.splitHit
#print axioms GP.Graph.eval
#print axioms GP.Graph.bounded
#print axioms GP.Graph.inner
#print axioms GP.Graph.additive
#print axioms GP.parity
#print axioms GP.getRaw
#print axioms GP.Family.maximum
#print axioms GP.Family.box
#print axioms GP.Family.exactCorrection
#print axioms GP.Family.exactTransfer
#print axioms GP.finiteNat
#print axioms GP.finiteGrid
#print axioms GP.Family.uniform
#print axioms GP.diffPower
#print axioms GP.loss
#print axioms GP.center
#print axioms GP.fitIndex
#print axioms GP.budget
#print axioms GP.Family.realization
#print axioms GP.Family.effective
#print axioms GP.Graph.pairConnected
#print axioms GP.Graph.dotsNotConnected
#print axioms GP.Graph.edgeExample
#print axioms GP.intSub
#print axioms GP.nextAt
#print axioms GP.subBound
#print axioms GP.subSame
#print axioms GP.blowLen
#print axioms GP.moreStep
#print axioms GP.moreBound
#print axioms GP.moreOne
#print axioms GP.moreMany
#print axioms GP.extraBound
#print axioms GP.extraStep
#print axioms GP.subBlow
#print axioms GP.Graph.cloneLen
#print axioms GP.Graph.cloneCount
#print axioms GP.errorAbsorb
#print axioms GP.inflate
#print axioms GP.topUp
#print axioms GP.Family.padLen
#print axioms GP.Family.padCount
#print axioms GP.Family.interpolate
#print axioms GP.Family.iffLimit
#print axioms GP.Family.lattice
#print axioms GP.recurs
#print axioms GP.band
#print axioms GP.bandTransfer
#print axioms GP.floorFit
#print axioms GP.Family.layers
#print axioms GP.Family.rationalCube
#print axioms GP.cancelCube
#print axioms GP.Family.nonvacuous
#check @GP.Graph.additive
#check @GP.leading
#check @GP.getRaw
#check @GP.Model.reservoir
#check @GP.Family.box
#check @GP.Family.exactCorrection
#check @GP.Family.exactTransfer
#check @GP.Family.realization
#check @GP.Family.effective
#check @GP.Graph.edgeExample
#check @GP.Graph.dotsNotConnected
#check @GP.Graph.cloneCount
#check @GP.Family.interpolate
#check @GP.Family.iffLimit
#check @GP.Family.lattice
#check @GP.Family.rationalCube
#check @GP.Family.nonvacuous

-- Clique

/- Simple graphs on positions of GP.Graph.
   Count each complete subset once by its first position. -/
namespace GP.Rows
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def B : Nat → Nat → Nat
 | _, 0 => 1
 | 0, _+1 => 0
 | n+1, k+1 => B n (k+1) + B n k

@[simp] theorem b0 (a : Nat) : B a 0 = 1 := by cases a <;> rfl
@[simp] theorem zeroB (k : Nat) : B 0 (k+1) = 0 := rfl
theorem pascal (a k : Nat) : B (a+1) (k+1) = B a (k+1) + B a k := by rw [B]
@[simp] theorem b1 (a : Nat) : B a 1 = a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pascal, ih, b0]

theorem mono {a b : Nat} (h : a ≤ b) (k : Nat) : B a k ≤ B b k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    cases k with
    | zero => simp
    | succ k => rw [pascal]; omega

theorem small {a k : Nat} (h : a < k) : B a k = 0 := by
  induction a generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ a ih =>
    cases k with
    | zero => omega
    | succ k => rw [pascal, ih (by omega), ih (by omega)]

theorem diag (a : Nat) : B a a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pascal, small (by omega), ih]

theorem convex {l u v h k : Nat} (p : 0 < k) (s : l ≤ u) (t : l ≤ v)
    (e : u + v = l + h) : B u k + B v k ≤ B l k + B h k := by
  cases k with
  | zero => omega
  | succ j =>
    have step (i : Nat) : B (l+i) (j+1) + B v (j+1) ≤ B l (j+1) + B (v+i) (j+1) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc, ← Nat.add_assoc v, pascal, pascal (v+i)]
        have := mono (show l+i ≤ v+i by omega) j
        omega
    simpa only [show l+(u-l)=u by omega, show v+(u-l)=h by omega] using step (u-l)

theorem triangular (a : Nat) : 2*B (a+1) 2 = a*(a+1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pascal (a+1) 1, b1, Nat.mul_add, ih, Nat.succ_mul a (a+1+1), Nat.mul_succ a (a+1)]
    omega

variable (R : Relation)
def step (F : Word → Nat) : Word → Nat
  | [] => 0
  | x :: w => step F w + F (w.filter (R.edge x))

def c (w : Word) : Nat → Nat
  | 0 => 1
  | k+1 => step R (fun v => c v k) w

@[simp] theorem c0 (w : Word) : c R w 0 = 1 := rfl
@[simp] theorem cnil (k : Nat) : c R [] (k+1) = 0 := rfl
theorem cons (x : Nat) (w : Word) (k : Nat) :
    c R (x::w) (k+1) = c R w (k+1) + c R (w.filter (R.edge x)) k := rfl
@[simp] theorem c1 (w : Word) : c R w 1 = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [cons, ih, c0, List.length_cons]

theorem twice (w : Word) (x y : Nat) :
    (w.filter (R.edge x)).filter (R.edge y) = (w.filter (R.edge y)).filter (R.edge x) := by
  simp only [List.filter_filter]
  congr 1
  funext z
  exact Bool.and_comm _ _

theorem perm {u v : Word} (h : u.Perm v) (k : Nat) : c R u k = c R v k := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    induction h with
    | nil => rfl
    | cons x p hp => rw [cons, cons R x _ k, hp, ih (p.filter (R.edge x))]
    | trans _ _ a b => exact a.trans b
    | swap x y w =>
      rw [cons, cons R x w, cons R x (y::w), cons R y w, List.filter_cons, List.filter_cons,
          R.sym y x]
      cases he : R.edge x y <;> simp only [Bool.false_eq_true, if_false, if_true]
      · omega
      · cases k with
        | zero => simp [Nat.add_comm, Nat.add_assoc]
        | succ k =>
          rw [cons R x _ k, cons R y _ k, twice R w y x]
          omega

theorem cap (w : Word) (k : Nat) : c R w k ≤ B w.length k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    induction w with
    | nil => exact Nat.le_refl 0
    | cons x w hw =>
      rw [cons, List.length_cons, pascal]
      exact Nat.add_le_add hw (Nat.le_trans (ih _) (mono (List.length_filter_le _ _) k))

theorem edgeCons (x : Nat) (w : Word) :
    c R (x::w) 2 = c R w 2 + (w.filter (R.edge x)).length := by rw [cons, c1]

/-- Equality in the edge bound makes every induced subgraph complete. -/
theorem full (w : Word) (h : c R w 2 = B w.length 2) (f : Nat → Bool) (k : Nat) :
    c R (w.filter f) k = B (w.filter f).length k := by
  induction w generalizing k with
  | nil => cases k <;> rfl
  | cons x w ih =>
    rw [edgeCons, List.length_cons, pascal, b1] at h
    change c R w 2 + (w.filter (R.edge x)).length = B w.length 2 + w.length at h
    have := cap R w 2
    have le := List.length_filter_le (R.edge x) w
    have eq : w.filter (R.edge x) = w := (List.filter_sublist _).eq_of_length (by omega)
    have rec := ih (by omega)
    rw [List.filter_cons]
    split
    · cases k with
      | zero => simp
      | succ k =>
        have all : (w.filter f).filter (R.edge x) = w.filter f := by
          apply List.filter_eq_self.mpr
          intro y hy
          exact List.filter_eq_self.mp eq _ (List.mem_filter.mp hy).1
        rw [cons, all, rec, rec, List.length_cons, pascal]
    · exact rec k

def deg (w : Word) (x : Nat) := (w.filter (R.edge x)).length
theorem degHead (x : Nat) (w : Word) : deg R (x::w) x = deg R w x := by
  simp [deg, List.filter_cons, R.irr]

def total (f : Nat → Nat) : Word → Nat
 | [] => 0
 | x::w => total f w + f x

theorem inc (x : Nat) (w v : Word) :
    total (deg R (x::w)) v = total (deg R w) v + deg R v x := by
  induction v with
  | nil => rfl
  | cons y v ih =>
    rw [total, total, ih]
    unfold deg
    rw [List.filter_cons, List.filter_cons, R.sym y x]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem hand (w : Word) : total (deg R w) w = 2*c R w 2 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [total, degHead, inc, ih, edgeCons]
    unfold deg
    omega

theorem totalLower (w : Word) (f : Nat → Nat) (t : Nat) (h : ∀ x ∈ w, t ≤ f x) :
    w.length*t ≤ total f w := by
  induction w with
  | nil => simp [total]
  | cons x w ih =>
    rw [List.length_cons, Nat.succ_mul, total]
    exact Nat.add_le_add (ih (fun y hy => h y (by simp [hy]))) (h x (by simp))

theorem least (w : Word) (f : Nat → Nat) (p : 0 < w.length) :
    ∃ x ∈ w, ∀ y ∈ w, f x ≤ f y := by
  induction w with
  | nil => simp at p
  | cons x w ih =>
    by_cases h : 0 < w.length
    · obtain ⟨z,hz,hmin⟩ := ih h
      by_cases le : f x ≤ f z
      · refine ⟨x, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | m
        · exact Nat.le_refl _
        · exact Nat.le_trans le (hmin _ m)
      · refine ⟨z, by simp [hz], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | m
        · omega
        · exact hmin _ m
    · have he := List.length_eq_zero.mp (show w.length = 0 by omega)
      subst w
      exact ⟨x, by simp, by simp⟩

theorem removeMin (w : Word) (p : 0 < w.length) :
    ∃ (x : Nat) (v : Word), w.Perm (x::v) ∧
     w.length * deg R v x ≤ 2*c R w 2 ∧
     ∀ y ∈ v, deg R v x ≤ deg R v y + 1 := by
  obtain ⟨x,hx,hmin⟩ := least w (deg R w) p
  let v := w.erase x
  have P : w.Perm (x::v) := List.perm_cons_erase hx
  have e (y : Nat) : deg R w y = deg R (x::v) y := (P.filter _).length_eq
  have ex := (e x).trans (degHead R x v)
  refine ⟨x,v,P,?_,?_⟩
  · rw [← ex, ← hand]
    exact totalLower w _ _ hmin
  · intro y hy
    have H := hmin y (P.mem_iff.mpr (List.mem_cons_of_mem _ hy))
    rw [ex, e y] at H
    unfold deg at H ⊢
    rw [List.filter_cons] at H
    split at H <;> (try simp only [List.length_cons] at H) <;> omega

theorem orderMin {w : Word} {a r : Nat} (ha : 2 ≤ a) (e : c R w 2 = B a 2 + r) :
    a ≤ w.length ∧ (0 < r → a < w.length) := by
  have H := cap R w 2
  constructor
  · by_cases p : a ≤ w.length
    · exact p
    have h := mono (show w.length+1 ≤ a by omega) 2
    rw [pascal, b1] at h
    change B w.length 2 + w.length ≤ B a 2 at h
    by_cases z : 2 ≤ a
    · have b : B 2 2 ≤ B a 2 := mono z 2
      have b' : B 2 2 = 1 := rfl
      have := small (show w.length < 2 by omega)
      omega
    · exact False.elim (by omega)
  · intro hr
    by_cases p : w.length ≤ a
    · have := mono p 2; omega
    · omega

end GP.Rows

-- Runner

/- Proposition 13. Direct proof of the colex inequality
   and the gap. No import of Kruskal--Katona or of an extremal theorem. -/
namespace GP.Rows
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable (R : Relation)

theorem pas2 (a : Nat) : B (a+1) 2 = B a 2 + a := by rw [pascal, b1]
theorem tri (a : Nat) : 2*B a 2 + a = a*a := by
  have h := triangular a
  rw [pas2, Nat.mul_succ] at h
  omega

theorem minBound {n a r t : Nat} (hr : r < a) (ord : a ≤ n)
    (extra : 0 < r → a < n) (degree : n*t ≤ 2*(B a 2 + r)) : t < a := by
  by_cases h : a ≤ t
  · have H := tri a
    by_cases p : 0 < r
    · have h' := Nat.mul_le_mul (extra p) h
      rw [Nat.succ_mul] at h'
      omega
    · have h' := Nat.mul_le_mul ord h
      omega
  · omega

theorem strictMin {n a r t : Nat} (hr : 2*r+2 ≤ a) (ord : a < n)
    (degree : n*t ≤ 2*(B a 2 + r)) : t+2 ≤ a := by
  have ht := tri a
  by_cases h : a ≤ t+1
  · have h' := Nat.mul_le_mul_left (a+1) h
    have h'' : (a+1)*t ≤ n*t := Nat.mul_le_mul_right t ord
    rw [Nat.mul_succ (a+1) t, Nat.succ_mul a a] at h'
    omega
  · omega

theorem noEdges {w : Word} (h : c R w 2 = 0) (k : Nat) (p : 0 < k) :
    c R w (k+1) = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [edgeCons] at h
    have e := List.length_eq_zero.mp (show (w.filter (R.edge x)).length = 0 by omega)
    rw [cons, ih (by omega), e]
    cases k with | zero => omega | succ _ => rfl

theorem bStep {a : Nat} (p : 0 < a) (k : Nat) :
    B a (k+1) = B (a-1) (k+1) + B (a-1) k := by
  simpa only [Nat.sub_add_cancel p] using pascal (a-1) k

theorem eStep {a : Nat} (p : 0 < a) :
    B a 2 = B (a-1) 2 + (a-1) := by
  simpa only [Nat.sub_add_cancel p] using pas2 (a-1)

/-- The upper bound for a graph with a triangular block and a partial row. -/
theorem colex (k : Nat) (pk : 0 < k) (w : Word) (a r : Nat) (hr : r < a)
    (e : c R w 2 = B a 2 + r) : c R w (k+1) ≤ B a (k+1) + B r k := by
  suffices all : ∀ n : Nat, ∀ v : Word, v.length = n → ∀ A b : Nat, b < A →
      c R v 2 = B A 2 + b → c R v (k+1) ≤ B A (k+1) + B b k from
    all _ _ rfl _ _ hr e
  intro n
  induction n with
  | zero =>
    intro v h A b _ _
    rw [List.length_eq_zero.mp h, cnil]
    omega
  | succ n ih =>
    intro v len A b hb ev
    by_cases hA : 2 ≤ A
    · obtain ⟨hl,he⟩ := orderMin R hA ev
      obtain ⟨x,u,permX,dg,_⟩ := removeMin R v (by omega)
      have lu := permX.length_eq
      rw [List.length_cons] at lu
      let t := deg R u x
      have ht : t < A := minBound hb hl he (ev ▸ dg)
      have ev' : c R u 2 + t = B A 2 + b := by
        rw [perm R permX 2, edgeCons] at ev
        exact ev
      have cap' : c R (u.filter (R.edge x)) k ≤ B t k := cap R _ _
      rw [perm R permX, cons]
      by_cases tb : t ≤ b
      · have rest := ih u (by omega) A (b-t) (by omega) (by omega)
        have cv := convex (l:=0) (u:=b-t) (v:=t) (h:=b) pk (by omega) (by omega) (by omega)
        rw [small pk] at cv
        omega
      · have step := eStep (show 0 < A by omega)
        have rest := ih u (by omega) (A-1) (A-1+b-t) (by omega) (by omega)
        have cv := convex (l:=b) (u:=A-1+b-t) (v:=t) (h:=A-1) pk (by omega) (by omega) (by omega)
        rw [bStep (show 0 < A by omega)]
        omega
    · rw [small (show A < 2 by omega)] at ev
      rw [noEdges R (by omega) k pk]
      omega

theorem triGap (k : Nat) (pk : 2 ≤ k) (w : Word) (a : Nat) (ha : 2 ≤ a)
    (len : a < w.length) (e : c R w 2 = B a 2)
    (live : ∀ y ∈ w, 0 < deg R w y) :
    c R w (k+1) + B (a-2) (k-1) ≤ B a (k+1) := by
  obtain ⟨x,v,hp,hdg,_⟩ := removeMin R w (by omega)
  let t := deg R v x
  have ht : t+2 ≤ a := strictMin (r:=0) (by omega) len (by rw [Nat.add_zero, ← e]; exact hdg)
  have tp : 0 < t := by
    have := live x (hp.mem_iff.mpr (by simp))
    unfold deg at this
    rw [(hp.filter _).length_eq, List.filter_cons, R.irr] at this
    simpa [t, deg] using this
  rw [perm R hp, edgeCons] at e
  change c R v 2 + t = _ at e
  have hs := eStep (show 0 < a by omega)
  have rest := colex R k (by omega) v (a-1) (a-1-t) (by omega) (by omega)
  have cv := convex (l:=1) (u:=a-1-t) (v:=t) (h:=a-2) (show 0 < k by omega)
    (by omega) (by omega) (by omega)
  rw [small (show 1 < k by omega)] at cv
  have bound : c R (v.filter (R.edge x)) k ≤ B t k := cap R _ _
  have split : B (a-1) k = B (a-2) k + B (a-2) (k-1) := by
    simpa only [show a-2+1=a-1 by omega, show k-1+1=k by omega] using pascal (a-2) (k-1)
  rw [perm R hp, cons, bStep (show 0 < a by omega)]
  omega

theorem jump {k r a : Nat} (pk : 2 ≤ k) (ra : 2*r+2 ≤ a) :
    B r (k-1) + B (r-1) (k-1) ≤ B (a-2) (k-1) := by
  have cv := convex (l:=0) (u:=r) (v:=r) (h:=2*r) (show 0 < k-1 by omega)
    (by omega) (by omega) (by omega)
  rw [small (show 0 < k-1 by omega)] at cv
  have := mono (show 2*r ≤ a-2 by omega) (k-1)
  have := mono (show r-1 ≤ r by omega) (k-1)
  omega

/-- All values other than the maximum are below the runner-up threshold. -/
theorem gap {k a r : Nat} (pk : 2 ≤ k) (kr : k ≤ r) (ra : 2*r+2 ≤ a)
    (w : Word) (e : c R w 2 = B a 2 + r) :
    c R w (k+1) = B a (k+1) + B r k ∨ c R w (k+1) ≤ B a (k+1) + B (r-1) k := by
  suffices all : ∀ n : Nat, ∀ v : Word, v.length = n → c R v 2 = B a 2 + r →
      c R v (k+1) = B a (k+1) + B r k ∨ c R v (k+1) ≤ B a (k+1) + B (r-1) k from
    all _ _ rfl e
  intro n
  induction n with
  | zero =>
    intro v h ev
    rw [List.length_eq_zero.mp h, cnil] at ev
    omega
  | succ n ih =>
    intro v len ev
    have hl := (orderMin R (by omega) ev).2 (by omega)
    obtain ⟨x,u,hp,hdg,hlive⟩ := removeMin R v (by omega)
    have lu := hp.length_eq
    rw [List.length_cons] at lu
    let t := deg R u x
    have ht : t+2 ≤ a := strictMin ra hl (ev ▸ hdg)
    rw [perm R hp, edgeCons] at ev
    change c R u 2 + t = _ at ev
    rw [perm R hp, cons]
    have bound : c R (u.filter (R.edge x)) k ≤ B t k := cap R _ _
    have kp : 0 < k := by omega
    by_cases zero : t = 0
    · have h := ih u (by omega) (by omega)
      rw [zero, small kp] at bound
      omega
    by_cases lt : t < r
    · right
      have rest := colex R k kp u a (r-t) (by omega) (by omega)
      have cv := convex (l:=1) (u:=t) (v:=r-t) (h:=r-1) kp (by omega) (by omega) (by omega)
      rw [small (show 1 < k by omega)] at cv
      omega
    have split : B r k = B (r-1) k + B (r-1) (k-1) := by
      simpa only [show r-1+1=r by omega, show k-1+1=k by omega] using pascal (r-1) (k-1)
    have j := jump pk ra
    by_cases eq : t = r
    · have triangularRow : c R u 2 = B a 2 := by omega
      by_cases size : u.length = a
      · left
        have work := full R u (by rw [size, triangularRow])
        have exactU := work (fun _ => true) (k+1)
        have trivialFilter : u.filter (fun _ => true) = u := List.filter_eq_self.mpr (by simp)
        rw [trivialFilter, size] at exactU
        have exactT : c R (u.filter (R.edge x)) k = B t k := work _ _
        rw [exactU, exactT, eq]
      · right
        have live : ∀ y ∈ u, 0 < deg R u y := by
          intro y hy
          have h : t ≤ deg R u y + 1 := hlive y hy
          omega
        have tg := triGap R k pk u a (by omega) (by omega) triangularRow live
        rw [eq] at bound
        omega
    · right
      have step := eStep (show 0 < a by omega)
      have rest := colex R k kp u (a-1) (a-1+r-t) (by omega) (by omega)
      have cv := convex (l:=r+1) (u:=t) (v:=a-1+r-t) (h:=a-2) kp (by omega) (by omega) (by omega)
      have f : B (r+1) k = B r k + B r (k-1) := by
        simpa only [show k-1+1=k by omega] using pascal r (k-1)
      have g : B (a-1) k = B (a-2) k + B (a-2) (k-1) := by
        simpa only [show a-2+1=a-1 by omega, show k-1+1=k by omega] using pascal (a-2) (k-1)
      rw [bStep (show 0 < a by omega)]
      omega

end GP.Rows

-- Witness

namespace GP.Rows
set_option maxHeartbeats 1500000

/-- S_n(E), at clique order d. -/
def Row (n E d q : Nat) : Prop :=
  ∃ G : Graph, G.size = n ∧ c G.rel G.w 2 = E ∧ c G.rel G.w d = q

def desc : Nat → Word
 | 0 => []
 | a+1 => a :: desc a

@[simp] theorem descLen (a : Nat) : (desc a).length = a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [desc,ih]

/-- At position i join precisely the earlier labels below p i. -/
def edges (p : Nat → Nat) : Relation where
  edge x y := if x < y then decide (x < p y) else if y < x then decide (y < p x) else false
  irr x := by simp
  sym x y := by
    by_cases h : x < y
    · simp [h,show ¬y < x by omega]
    · by_cases g : y < x
      · simp [g,h]
      · simp [g,h]

theorem cut (p : Nat → Nat) (i m : Nat) (h : m ≤ i) :
    (desc m).filter ((edges p).edge i) = desc (min m (p i)) := by
  induction m with
  | zero => simp [desc]
  | succ m ih =>
    rw [desc,List.filter_cons,ih (by omega)]
    have hi : (edges p).edge i m = decide (m < p i) := by
      simp [edges, show ¬i < m by omega, show m < i by omega]
    rw [hi]
    by_cases hm : m < p i
    · simp only [decide_eq_true hm, if_true, Nat.min_eq_left (show m+1 ≤ p i by omega),
        Nat.min_eq_left (show m ≤ p i by omega),desc]
    · simp [hm, Nat.min_eq_right (show p i ≤ m by omega), Nat.min_eq_right (show p i ≤ m+1 by omega)]

theorem addNext (p : Nat → Nat) (i k : Nat) :
    c (edges p) (desc (i+1)) (k+1) =
      c (edges p) (desc i) (k+1) + c (edges p) (desc (min i (p i))) k := by
  rw [desc,cons,cut p i i (Nat.le_refl i)]

theorem complete (p : Nat → Nat) (i k : Nat) (H : ∀ j, j < i → j ≤ p j) :
    c (edges p) (desc i) k = B i k := by
  induction i generalizing k with
  | zero => cases k <;> rfl
  | succ i ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hi := ih (H := fun j hj => H j (by omega))
      rw [addNext, Nat.min_eq_left (H i (by omega)), hi, hi, pascal]

def profile (a b z i : Nat) : Nat :=
  if i < a then a else if i = a then b else if i = a+1 then z else 0

theorem witnessCount {a b z n : Nat} (hb : b ≤ a) (hz : z ≤ a) (hn : a+2 ≤ n)
    (k : Nat) (kp : 0 < k) :
    c (edges (profile a b z)) (desc n) (k+1) = B a (k+1) + B b k + B z k := by
  let p := profile a b z
  have full' (i j : Nat) (hi : i ≤ a) : c (edges p) (desc i) j = B i j := by
    apply complete
    intro m hm
    simp [p, profile, show m < a by omega, show m ≤ a by omega]
  change c (edges p) _ _ = _
  induction hn with
  | refl =>
    have h : p (a+1) = z := by simp [p, profile, show ¬a+1<a by omega]
    have e : p a = b := by simp [p, profile]
    rw [addNext, addNext p a k, h, e, Nat.min_eq_right hb, Nat.min_eq_right (show z ≤ a+1 by omega),
        full' _ _ (Nat.le_refl a), full' b _ hb, full' z _ hz]
  | @step i hn ih =>
    change a+2 ≤ i at hn
    have emp : p i = 0 := by
      simp [p,profile, show ¬i < a by omega, show ¬i=a by omega, show ¬i=a+1 by omega]
    rw [addNext, emp, Nat.min_eq_right (Nat.zero_le _), ih, full' 0 k (by omega), small kp, Nat.add_zero]

theorem realize {a b z n k : Nat} (hb : b ≤ a) (hz : z ≤ a) (hn : a+2 ≤ n) (kp : 2 ≤ k) :
    Row n (B a 2 + b + z) (k+1) (B a (k+1) + B b k + B z k) := by
  refine ⟨⟨edges (profile a b z),desc n⟩,descLen n,?_,witnessCount hb hz hn k (by omega)⟩
  simpa only [b1] using witnessCount hb hz hn 1 (by omega)

/-- Equation (24). Both values occur and no other count lies above the second. -/
theorem proposition13 {n a r k : Nat} (pk : 2 ≤ k) (kr : k ≤ r)
    (ra : 2*r+2 ≤ a) (hn : a+2 ≤ n) :
    let U := B a (k+1) + B r k
    let g := B (r-1) (k-1)
    0 < g ∧ g ≤ U ∧ Row n (B a 2 + r) (k+1) U ∧
    Row n (B a 2 + r) (k+1) (U-g) ∧
    ∀ q, Row n (B a 2 + r) (k+1) q → q = U ∨ q ≤ U-g := by
  dsimp only
  have split : B r k = B (r-1) k + B (r-1) (k-1) := by
    simpa only [show r-1+1=r by omega, show k-1+1=k by omega] using pascal (r-1) (k-1)
  have pos := mono (show k-1 ≤ r-1 by omega) (k-1)
  rw [diag] at pos
  have shift : B a (k+1) + B r k - B (r-1) (k-1) = B a (k+1) + B (r-1) k := by omega
  rw [shift]
  refine ⟨pos,by omega,?_,?_,?_⟩
  · have h := realize (show r ≤ a by omega) (show 0 ≤ a by omega) hn pk
    simpa only [small (show 0 < k by omega), Nat.add_zero] using h
  · have h := realize (show r-1 ≤ a by omega) (show 1 ≤ a by omega) hn pk
    rw [small (show 1 < k by omega), Nat.add_zero, show B a 2 + (r-1) + 1 = B a 2 + r by omega] at h
    exact h
  · rintro q ⟨G,_,e,e'⟩
    rw [← e']
    exact gap G.rel pk kr ra G.w e

end GP.Rows

-- Missing

namespace GP.Rows
set_option maxHeartbeats 1500000

/-- Sum over 0 ≤ i < n. -/
def sum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | i+1 => sum f i + f i

theorem sumMono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) : sum f a ≤ sum f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [sum]; omega

theorem sumSpan (f : Nat → Nat) (a b : Nat) :
    sum f (a+b) = sum f a + sum (fun i => f (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, sum, ih, sum, Nat.add_assoc]

theorem sumLe {f g : Nat → Nat} (b : Nat) (h : ∀ i, i < b → f i ≤ g i) :
    sum f b ≤ sum g b := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [sum,sum]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h b (by omega))

theorem sumConst (b z : Nat) : sum (fun _ => z) b = b*z := by
  induction b with
  | zero => simp [sum]
  | succ b ih => rw [sum,ih,Nat.succ_mul]

def Missing (n d E q : Nat) : Prop :=
  ¬ Row n E d q ∧ ∃ l u, Row n E d l ∧ Row n E d u ∧ l < q ∧ q < u

noncomputable def flag (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

theorem yes {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
theorem no {p : Prop} (h : ¬ p) : flag p = 0 := by simp [flag,h]

noncomputable def holes (n d E : Nat) := sum (fun q => flag (Missing n d E q)) (B n d + 1)
noncomputable def H (n d : Nat) := sum (holes n d) (B n 2 + 1)

theorem rowCap {n d E q : Nat} (h : Row n E d q) : q ≤ B n d := by
  obtain ⟨G,sz,_,eq⟩ := h
  rw [← eq, ← sz]
  exact cap G.rel G.w _

theorem rowHoles {n k a r : Nat} (pk : 2 ≤ k) (kr : k ≤ r)
    (ra : 2*r+2 ≤ a) (hn : a+2 ≤ n) :
    B (r-1) (k-1) - 1 ≤ holes n (k+1) (B a 2 + r) := by
  let U := B a (k+1) + B r k
  let g := B (r-1) (k-1)
  let F := fun q => flag (Missing n (k+1) (B a 2 + r) q)
  obtain ⟨pg,gu,up,lo,cut⟩ := proposition13 pk kr ra hn
  have capU : U ≤ B n (k+1) := rowCap up
  change 0 < g at pg
  change g ≤ U at gu
  have span : ∀ i, i < g-1 → 1 ≤ F (U-g+1+i) := by
    intro i hi
    apply Nat.le_of_eq
    symm
    apply yes
    refine ⟨fun h => ?_,U-g,U,lo,up,by omega,by omega⟩
    have := cut _ h
    change U-g+1+i = U ∨ U-g+1+i ≤ U-g at this
    omega
  have block := sumLe (f:=fun _ => 1) (g:=fun i => F (U-g+1+i)) (g-1) span
  rw [sumConst, Nat.mul_one] at block
  have full := sumMono F (show U-g+1+(g-1) ≤ B n (k+1)+1 by omega)
  rw [sumSpan] at full
  change g-1 ≤ sum F (B n (k+1)+1)
  omega

/-- This truncated summand is zero for a < 2k+2.
    For larger a it equals binom(R_a,k) - R_a + k - 1. -/
def term (k a : Nat) := B ((a-2)/2) k - (((a-2)/2)+1-k)

theorem block {n k a : Nat} (pk : 2 ≤ k) (hn : a+2 ≤ n) :
    term k a ≤ sum (fun r => holes n (k+1) (B a 2 + r)) a := by
  let f := fun r => holes n (k+1) (B a 2 + r)
  have bound (z : Nat) (hz : 2*z+2 ≤ a) : B z k ≤ sum f (z+1) + (z+1-k) := by
    induction z with
    | zero => rw [small (show 0 < k by omega)]; omega
    | succ z ih =>
      have rec := ih (by omega)
      by_cases good : k ≤ z+1
      · have hb : B z (k-1) - 1 ≤ f (z+1) := rowHoles pk good hz hn
        have bs : B (z+1) k = B z k + B z (k-1) := by
          simpa only [show k-1+1=k by omega] using pascal z (k-1)
        rw [bs,sum]
        omega
      · rw [small (show z+1 < k by omega)]
        omega
  unfold term
  by_cases large : 2 ≤ a
  · have := bound ((a-2)/2) (by omega)
    have h := sumMono f (show (a-2)/2+1 ≤ a by omega)
    exact Nat.le_trans (Nat.sub_le_iff_le_add.mpr this) h
  · rw [small (show (a-2)/2 < k by omega)]
    omega

theorem blocks {n k : Nat} (pk : 2 ≤ k) (b : Nat) (hn : b+1 ≤ n) :
    sum (term k) b ≤ sum (holes n (k+1)) (B b 2) := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [sum, pas2, sumSpan]
    exact Nat.add_le_add (ih (by omega)) (block pk hn)

/-- Equation (25), finite lower bound on the actual count of missing pairs. -/
theorem finite25 {n k : Nat} (pk : 2 ≤ k) (hn : 2*k+4 ≤ n) :
    sum (term k) (n-1) ≤ H n (k+1) := by
  apply Nat.le_trans (blocks (n:=n) pk (n-1) (by omega))
  apply sumMono
  have := mono (show n-1 ≤ n by omega) 2
  omega

theorem twiceBlocks (k m : Nat) :
    2*B m (k+1) ≤ sum (term k) (2*m+2) + m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have one : B m k ≤ term k (2*m+2) + (m+1) := by
      unfold term
      rw [show (2*m+2-2)/2=m by omega]
      omega
    have two : B m k ≤ term k (2*m+3) + (m+1) := by
      unfold term
      rw [show (2*m+3-2)/2=m by omega]
      omega
    have rec : (m+1)*(m+1+1) = m*(m+1)+2*(m+1) := by
      rw [Nat.succ_mul, Nat.mul_succ m (m+1)]
      omega
    rw [show 2*(m+1)+2=2*m+2+1+1 by omega, sum, sum, pascal, rec]
    omega

def fac : Nat → Nat
 | 0 => 1
 | k+1 => (k+1)*fac k

theorem point (n k : Nat) : (k+1)*B (n+1) (k+1) = (n+1)*B n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [small (show 1 < k+1+1 by omega),zeroB]; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pascal (n+1) (k+1), Nat.mul_add, ih (k+1), Nat.succ_mul (k+1), ih k,
          ← Nat.add_assoc, ← Nat.mul_add, ← pascal n k, Nat.succ_mul (n+1)]

theorem falling (n d t : Nat) (h : t+d ≤ n+1) : t^d ≤ fac d * B n d := by
  induction d generalizing n with
  | zero => simp [fac]
  | succ d ih =>
    cases n with
    | zero =>
      have : t = 0 := by omega
      rw [this, Nat.pow_succ, Nat.mul_zero]
      omega
    | succ n =>
      rw [fac, Nat.mul_comm (d+1), Nat.mul_assoc, point, Nat.mul_comm (n+1),
        ← Nat.mul_assoc, Nat.pow_succ]
      exact Nat.mul_le_mul (ih n (by omega)) (by omega)

/-- A polynomial lower bound with the leading constant in (19), after
    clearing the denominator. The O(n^2) term suffices for every d ≥ 3. -/
theorem quantitative19 {n k : Nat} (pk : 2 ≤ k) (hn : 2*k+4 ≤ n) :
    (n-(2*k+4))^(k+1) ≤ 2^k * fac (k+1) * (H n (k+1) + n*n) := by
  let m := (n-3)/2
  have sm : 2*m+2 ≤ n-1 := by unfold m; omega
  have span := Nat.le_trans (sumMono (term k) sm) (finite25 pk hn)
  have f := twiceBlocks k m
  have mm := Nat.mul_le_mul (show m ≤ n by omega) (show m+1 ≤ n by omega)
  have h : 2*B m (k+1) ≤ H n (k+1) + n*n := by omega
  have q := falling m (k+1) (m-k) (by unfold m; omega)
  have t : n-(2*k+4) ≤ 2*(m-k) := by unfold m; omega
  calc
    _ ≤ (2*(m-k))^(k+1) := Nat.pow_le_pow_left t _
    _ = 2^k * (2 * (m-k)^(k+1)) := by rw [Nat.mul_pow, Nat.pow_succ 2, Nat.mul_assoc]
    _ ≤ 2^k * (2 * (fac (k+1)*B m (k+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q)
    _ = 2^k * fac (k+1) * (2*B m (k+1)) := by
      rw [← Nat.mul_assoc 2, Nat.mul_comm 2 (fac _), Nat.mul_assoc (fac _), Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ h
end GP.Rows

-- Cover

namespace GP.Rows
set_option maxHeartbeats 1500000

def Covers (P : Nat → Prop) (l u : Nat) := ∀ q, l ≤ q → q ≤ u → P q

/-- Only upward steps matter. No monotonicity or lower bound on
    intermediate values is needed. W is the difference of the endpoints. -/
theorem crossing (f : Nat → Nat) (t W : Nat)
    (step : ∀ i, i < t → f (i+1) ≤ f i + W + 1)
    (q : Nat) (l : f 0 ≤ q) (u : q ≤ f t + W) :
    ∃ i, i ≤ t ∧ f i ≤ q ∧ q ≤ f i + W := by
  induction t with
  | zero => exact ⟨0,by omega,l,u⟩
  | succ t ih =>
    by_cases h : q ≤ f t + W
    · obtain ⟨i,hi,lo,up⟩ := ih (fun i j => step i (by omega)) h
      exact ⟨i, by omega,lo,up⟩
    · have := step t (by omega)
      exact ⟨t+1,by omega,by omega,u⟩

theorem path {P : Nat → Prop} (f : Nat → Nat) (t W : Nat)
    (step : ∀ i, i < t → f (i+1) ≤ f i + W + 1)
    (localCover : ∀ i, i ≤ t → Covers P (f i) (f i+W)) :
    Covers P (f 0) (f t+W) := by
  intro q h g
  obtain ⟨i,a,b,c⟩ := crossing f t W step q h g
  exact localCover i a q b c

/-- Each pair is a weight and its largest digit. Smallest weights come last. -/
abbrev Scales := List (Nat × Nat)
def width : Scales → Nat
 | [] => 0
 | (a,b)::s => b*a + width s

def room : Scales → Prop
 | [] => True
 | (a,_)::s => a ≤ width s+1 ∧ room s

/-- The extra index records the total number of neighbors used. -/
inductive Pick : Scales → Nat → Nat → Prop
 | nil : Pick [] 0 0
 | cons {s : Scales} {a b z v e : Nat} :
     z ≤ b → Pick s e v → Pick ((a,b)::s) (z+e) (z*a+v)

theorem digits {s : Scales} (h : room s) (q : Nat) (hq : q ≤ width s) :
    ∃ e, Pick s e q := by
  induction s generalizing q with
  | nil =>
    rw [width] at hq
    rw [show q=0 by omega]
    exact ⟨0,.nil⟩
  | cons p s ih =>
    obtain ⟨a,b⟩ := p
    rw [room] at h
    rw [width] at hq
    have step : ∀ i, i < b → (i+1)*a ≤ i*a + width s+1 := by
      intro i _
      rw [Nat.succ_mul]
      omega
    obtain ⟨z,hz,lo,hi⟩ := crossing (fun i => i*a) b (width s) step q (by simp) hq
    obtain ⟨e,he⟩ := ih h.2 (q-z*a) (by omega)
    exact ⟨z+e, (Nat.add_sub_of_le lo) ▸ (Pick.cons (a:=a) hz he)⟩

def budget : Scales → Nat
 | [] => 0
 | (_,b)::s => b + budget s

theorem Pick.edgeBound {s : Scales} {e y : Nat} (h : Pick s e y) : e ≤ budget s := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hz _ ih => rw [budget]; exact Nat.add_le_add hz ih

/-- Adjacent ratio test, including the first digit of weight one. -/
inductive Ratios : Scales → Prop
 | singleton (b : Nat) : Ratios [(1,b)]
 | next {s : Scales} {a b a' b' : Nat} :
     a' ≤ b*a + 1 → Ratios ((a,b)::s) → Ratios ((a',b')::(a,b)::s)

theorem Ratios.valid {s : Scales} (h : Ratios s) : room s := by
  induction h with
  | singleton b => simp [room,width]
  | next step _ ih => rw [room,width]; exact ⟨by omega, ih⟩

/-- Final pair and linear part of (15), for any actual attainable predicate. -/
theorem nonlinear {s : Scales} (fit : room s) (P : Nat → Prop) (base : Nat → Nat) (t : Nat)
    (jumps : ∀ i, i < t → base (i+1) ≤ base i + width s + 1)
    (produce : ∀ i, i ≤ t → ∀ e v, Pick s e v → P (base i+v)) :
    Covers P (base 0) (base t+width s) := by
  apply path (P:=P) base t (width s) jumps
  intro i hi q lo up
  obtain ⟨e,he⟩ := digits fit (q-base i) (by omega)
  simpa only [Nat.add_sub_of_le lo] using produce i hi e _ he

/-- A more general form of the interval junction in (21)--(23). -/
theorem box {s : Scales} {J : Nat} {P : Nat → Prop} (fit : room s)
    (targets : ∀ e v, Pick s e v → P (J+v)) : Covers P J (J+width s) := by
  intro q lo up
  obtain ⟨e,he⟩ := digits fit (q-J) (by omega)
  simpa only [Nat.add_sub_of_le lo] using targets e _ he

theorem meet {P : Nat → Prop} {A B C D : Nat} (left : Covers P A B)
    (right : Covers P C D) (touch : C ≤ B+1) : Covers P A D := by
  intro q l u
  by_cases h : q ≤ B
  · exact left q l h
  · exact right q (by omega) u

/-- First baseline may lie below the beginning of the box. -/
theorem lowerJoin {s : Scales} {J lo hi : Nat} {P : Nat → Prop} (fit : room s)
    (targets : ∀ e v, Pick s e v → P (J+v))
    (right : Covers P lo hi) (reach : lo ≤ J+width s+1) : Covers P J hi :=
  meet (box fit targets) right reach

end GP.Rows

-- Helpers
/- New vertices are built as fresh labels. Existing vertices, including
   independent twins if any, retain their entire adjacency table. -/
namespace GP.Rows
set_option maxHeartbeats 1500000
variable {R S : Relation} {w : Word} {k : Nat}

def Agrees (R S : Relation) (w : Word) :=
  ∀ x ∈ w, ∀ y ∈ w, R.edge x y = S.edge x y

theorem same (h : Agrees R S w) (j : Nat) : c R w j = c S w j := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    induction w with
    | nil => rfl
    | cons x v hv =>
      have tail : Agrees R S v := fun a ha b hb => h a (by simp [ha]) b (by simp [hb])
      have f : v.filter (R.edge x) = v.filter (S.edge x) :=
        List.filter_congr (fun y hy => h x (by simp) y (by simp [hy]))
      rw [cons, cons S, hv tail, f]
      exact congrArg _ (ih (fun a ha b hb =>
        tail a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1))

def fresh (w : Word) := total id w + 1

theorem outside (w : Word) : fresh w ∉ w := by
  have bound (v : Word) (x : Nat) (m : x ∈ v) : x ≤ total id v := by
    induction v with
    | nil => simp at m
    | cons y v ih =>
      rw [total]
      change x ≤ total id v + y
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := ih m; omega
  intro h
  have := bound _ _ h
  unfold fresh at this
  omega

def cone (S : Relation) (x : Nat) (f : Nat → Bool) : Relation where
  edge a b := if a=x then if b=x then false else f b else if b=x then f a else S.edge a b
  irr a := by by_cases h : a=x <;> simp [h,S.irr]
  sym a b := by
    by_cases h : a=x <;> by_cases g : b=x <;> simp [h,g,S.sym a b]

/-- A neighborhood can be listed in any order. -/
def Available (w u : Word) := ∃ f : Nat → Bool, (w.filter f).Perm u

inductive Helpers (R : Relation) (w : Word) (k : Nat) : Nat → Nat → Nat → Prop
 | nil : Helpers R w k 0 0 0
 | add {h e v : Nat} {u : Word} : Available w u → Helpers R w k h e v →
     Helpers R w k (h+1) (e+u.length) (v+c R u (k+1))

theorem Helpers.combine {h e v h' e' v' : Nat}
    (a : Helpers R w k h e v) (b : Helpers R w k h' e' v') :
    Helpers R w k (h+h') (e+e') (v+v') := by
  induction b with
  | nil => exact a
  | add av _ ih => simpa only [Nat.add_assoc] using Helpers.add av ih

/-- Adjoin all requested helpers, with exactly the sum of their
    neighborhood sizes as new edges and no helper-helper edges. -/
theorem Helpers.build {h e v : Nat} (a : Helpers R w k h e v) :
    ∃ (S : Relation) (p : Word), p.length = h ∧ (∀ x ∈ p, x ∉ w) ∧ Agrees S R w ∧
      c S (p++w) 2 = c R w 2 + e ∧ c S (p++w) (k+2) = c R w (k+2) + v := by
  induction a with
  | nil => exact ⟨R,[],rfl,by simp,fun _ _ _ _ => rfl,rfl,rfl⟩
  | @add h e v u hu _ ih =>
    obtain ⟨S,p,sz,dis,keep,edgesOld,countOld⟩ := ih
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
    have cn : c T (w.filter f) (k+1) = c R u (k+1) := by
      have sub : Agrees T R (w.filter f) :=
        fun i hi j hj => onW i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1
      rw [same sub, perm R pf]
    refine ⟨T,x::p,by simp [sz],?_,onW,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · intro m
        exact away (List.mem_append.mpr (Or.inr m))
      · exact dis y m
    · rw [List.cons_append,edgeCons,same untouched,edgesOld,neigh,pf.length_eq,Nat.add_assoc]
    · rw [List.cons_append,cons,same untouched,countOld,neigh,cn,Nat.add_assoc]

theorem Helpers.row {h e v : Nat} (a : Helpers R w k h e v) :
    Row (w.length+h) (c R w 2+e) (k+2) (c R w (k+2)+v) := by
  obtain ⟨S,p,sz,_,_,he,hv⟩ := a.build
  exact ⟨⟨S,p++w⟩,by simp [Graph.size,sz,Nat.add_comm],he,hv⟩

end GP.Rows

-- Linear

namespace GP.Rows
set_option maxHeartbeats 1500000
variable {R : Relation} {w u v : Word} {k : Nat}

def Joined (R : Relation) (u v : Word) :=
  ∀ x ∈ u, ∀ y ∈ v, R.edge x y = true

def Independent (R : Relation) (u : Word) :=
  ∀ x ∈ u, ∀ y ∈ u, R.edge x y = false

theorem linearCount (i : Independent R u) (j : Joined R u v) (k : Nat) :
    c R (u++v) (k+1) = c R v (k+1) + u.length * c R v k := by
  induction u with
  | nil => simp
  | cons x u ih =>
    have i' : Independent R u := fun a ha b hb => i a (by simp [ha]) b (by simp [hb])
    have j' : Joined R u v := fun a ha => j a (by simp [ha])
    have hf : u.filter (R.edge x) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by rw [i x (by simp) y (by simp [hy])]; decide)
    have hg : v.filter (R.edge x) = v := List.filter_eq_self.mpr (j x (by simp))
    rw [List.cons_append,cons,List.filter_append,hf,hg,List.nil_append,ih i' j',
        List.length_cons,Nat.succ_mul,Nat.add_assoc]

theorem independentZero (i : Independent R u) (kp : 0 < k) : c R u (k+1) = 0 := by
  have f := linearCount (v:=[]) i (by simp [Joined]) k
  cases k with
  | zero => omega
  | succ k => simpa using f

/-- Q is fixed. Each allowed prefix may be reused by other helpers. -/
def Digit (R : Relation) (w : Word) (k a b l j : Nat) :=
  ∃ Q : Word, Q.length = l ∧ c R Q k = a ∧ c R Q (k+1) = j ∧
    ∀ z, z ≤ b → ∃ U : Word, U.length = z ∧ Independent R U ∧ Joined R U Q ∧ Available w (U++Q)

inductive Bank (R : Relation) (w : Word) (k : Nat) : Scales → Nat → Nat → Prop
 | nil : Bank R w k [] 0 0
 | next {s : Scales} {a b l j L J : Nat} :
     Digit R w k a b l j → Bank R w k s L J → Bank R w k ((a,b)::s) (L+l) (J+j)

variable {s : Scales} {L J : Nat}
theorem Bank.read (bank : Bank R w k s L J) {e y : Nat} (sel : Pick s e y) :
    Helpers R w k s.length (L+e) (J+y) := by
  induction sel generalizing L J with
  | nil => cases bank; exact .nil
  | @cons s a b z y e hz _ ih =>
    cases bank with
    | @next _ _ _ l j L J digit rest =>
      obtain ⟨Q,hq,ha,hj,available⟩ := digit
      obtain ⟨U,hu,ind,conn,av⟩ := available z hz
      have work := Helpers.add av (ih rest)
      rw [List.length_append,hu,hq,linearCount ind conn,hu,ha,hj] at work
      rw [List.length_cons,show L+l+(z+e)=L+e+(z+l) by omega,show J+j+(z*a+y)=J+y+(j+z*a) by omega]
      exact work

def Pool (R : Relation) (w : Word) (b : Nat) :=
  ∀ z, z ≤ b → ∃ U : Word, U.length = z ∧ Independent R U ∧ Available w U

/-- The compensator uses exactly the unspent budget. -/
theorem balance (kp : 0 < k) (bank : Bank R w k s L J) (pool : Pool R w (budget s))
    {e y : Nat} (sel : Pick s e y) :
    Helpers R w k (s.length+1) (L+budget s) (J+y) := by
  obtain ⟨U,l,i,a⟩ := pool (budget s-e) (by omega)
  have he := sel.edgeBound
  have h := Helpers.add a (bank.read sel)
  rw [l,independentZero i kp,Nat.add_zero,show L+e+(budget s-e)=L+budget s by omega] at h
  exact h

theorem fixedEdges (kp : 0 < k) (bank : Bank R w k s L J) (pool : Pool R w (budget s))
    (fit : room s) (y : Nat) (hy : y ≤ width s) :
    Helpers R w k (s.length+1) (L+budget s) (J+y) := by
  obtain ⟨e,sel⟩ := digits fit y hy
  exact balance kp bank pool sel

end GP.Rows

-- Transfer

namespace GP.Rows
set_option maxHeartbeats 1500000
variable {R : Relation} {w U Q : Word} {k t : Nat}

theorem rightMono (R : Relation) (u v : Word) (j : Nat) :
    c R v j ≤ c R (u++v) j := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons x u ih =>
    cases j with
    | zero => exact Nat.le_refl _
    | succ j => rw [List.cons_append,cons]; omega

theorem separate (R : Relation) (u v : Word) (j : Nat) :
    c R u (j+1) + c R v (j+1) ≤ c R (u++v) (j+1) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [cons,List.cons_append,cons R x (u++v),List.filter_append]
    have h := rightMono R (v.filter (R.edge x)) (u.filter (R.edge x)) j
    rw [perm R (List.perm_append_comm (l₁:=v.filter (R.edge x)))] at h
    omega

/-- Count a guaranteed subfamily of mixed cliques by the first U-vertex. -/
theorem mixed (j : Joined R U Q) (kp : 0 < k) :
    c R U (k+1) + c R Q (k+1) + U.length*c R Q k ≤ c R (U++Q) (k+1) := by
  induction U with
  | nil => simp
  | cons x u ih =>
    have h := ih (fun a ha => j a (by simp [ha]))
    have all : Q.filter (R.edge x) = Q := List.filter_eq_self.mpr (j x (by simp))
    have sc : c R (u.filter (R.edge x)) k + c R Q k ≤ c R (u.filter (R.edge x)++Q) k := by
      cases k with | zero => omega | succ r => exact separate R _ _ r
    rw [cons,List.cons_append,cons R x (u++Q),List.filter_append,all,List.length_cons,Nat.succ_mul]
    omega

/-- k blocks, each of size at least t. Edges within each block are free. -/
inductive Groups (R : Relation) (t : Nat) : Nat → Word → Prop
 | empty : Groups R t 0 []
 | more {j : Nat} {u v : Word} :
     t ≤ u.length → Joined R u v → Groups R t j v → Groups R t (j+1) (u++v)

theorem Groups.many (g : Groups R t k Q) : t^k ≤ c R Q k := by
  induction g with
  | empty => simp
  | @more j u v size conn _ ih =>
    cases j with
    | zero => simp; omega
    | succ j =>
      have m := mixed conn (k:=j+1) (by omega)
      have bound := Nat.mul_le_mul size ih
      rw [Nat.pow_succ, Nat.mul_comm]
      omega

theorem move (R : Relation) (x : Nat) (l r : Word) (k : Nat) :
    c R (x::l) (k+1) + c R r (k+1) ≤
    c R l (k+1) + c R (x::r) (k+1) + B l.length k := by
  have up := Nat.le_trans (cap R _ k) (mono (List.length_filter_le (R.edge x) l) k)
  rw [cons,cons R x r]
  omega

theorem rotate (R : Relation) (x : Nat) (u v : Word) (k : Nat) :
    c R ((x::u)++v) k = c R (u++(x::v)) k := by
  have p := List.perm_append_comm (l₁:=[x]) (l₂:=u)
  have e := perm R (p.append_right v) k
  simpa only [List.append_assoc,List.singleton_append] using e

/-- No independence is required in U. Move one neighbor from the
    second helper to the first, keeping the total degree fixed. -/
theorem transfer {P : Nat → Prop} (R : Relation) (U Q : Word) (k A W : Nat)
    (wide : B (U.length+Q.length-1) k ≤ W+1)
    (localC : ∀ l r : Word, U=l++r →
      Covers P (A+c R (l++Q) (k+1)+c R r (k+1)) (A+c R (l++Q) (k+1)+c R r (k+1)+W)) :
    Covers P (A+c R Q (k+1)+c R U (k+1)) (A+c R (U++Q) (k+1)+W) := by
  induction U generalizing Q with
  | nil => simpa using localC [] [] rfl
  | cons x u ih =>
    have old := localC [] (x::u) rfl
    simp only [List.nil_append] at old
    have wide' : B (u.length+(x::Q).length-1) k ≤ W+1 := by
      rw [List.length_cons] at wide ⊢
      rw [show u.length+(Q.length+1)=u.length+1+Q.length by omega]
      exact wide
    have new := ih (x::Q) wide' (by
      intro l r e
      have h := localC (x::l) r (by simp only [List.cons_append,e])
      rw [rotate] at h
      exact h)
    rw [rotate]
    have m := move R x Q u k
    have le := mono (show Q.length ≤ (x::u).length + Q.length - 1 by simp; omega) k
    exact meet old new (by omega)

end GP.Rows

-- Interval

namespace GP.Rows
set_option maxHeartbeats 1500000
variable {R : Relation} {w U Q : Word} {k t L J : Nat} {s : Scales}

theorem isolated (R : Relation) (w : Word) (k p : Nat) : Helpers R w k p 0 0 := by
  induction p with
  | zero => exact .nil
  | succ p ih =>
    have a : Available w [] := by
      refine ⟨fun _ => false,?_⟩
      have empty : w.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
      rw [empty]
    simpa using Helpers.add a ih

/-- All assumptions are on the input core. The two final helpers,
    linear helpers, common compensator and isolates are constructed. -/
structure Template (R : Relation) (w U Q : Word) (k t : Nat) (s : Scales) (L J : Nat) : Prop where
  positive : 0 < k
  bank : Bank R w k s L J
  pool : Pool R w (budget s)
  fit : room s
  length : t ≤ U.length
  cross : Joined R U Q
  groups : Groups R t k Q
  wide : B (U.length+Q.length-1) k ≤ width s+1
  allowed : ∀ l r : Word, U=l++r → Available w (l++Q) ∧ Available w r

def baseline (R : Relation) (w U Q : Word) (k J : Nat) :=
  c R w (k+2)+J+c R Q (k+1)+c R U (k+1)

def extra (s : Scales) (L : Nat) (U Q : Word) := L+budget s+(U.length+Q.length)

/-- A constructive interval in the actual graph row, with the size
    and edge count independent of every chosen increment. -/
theorem coreInterval (b : Template R w U Q k t s L J)
    {n : Nat} (space : w.length+s.length+3 ≤ n) :
    Covers (Row n (c R w 2 + extra s L U Q) (k+2))
      (baseline R w U Q k J) (baseline R w U Q k J+t^(k+1)+width s) := by
  let P := Row n (c R w 2 + extra s L U Q) (k+2)
  have covers : Covers P (baseline R w U Q k J)
      (c R w (k+2)+J+c R (U++Q) (k+1)+width s) := by
    apply transfer (P:=P) R U Q k (c R w (k+2)+J) (width s) b.wide
    intro l r e q lo up
    let A := c R w (k+2)+J+c R (l++Q) (k+1)+c R r (k+1)
    change A ≤ q at lo
    change q ≤ A + width s at up
    have helpers := fixedEdges b.positive b.bank b.pool b.fit (q-A) (by omega)
    obtain ⟨al,ar⟩ := b.allowed l r e
    have both := Helpers.add ar (Helpers.add al helpers)
    let p := n-(w.length+s.length+3)
    have actual := (both.combine (isolated R w k p)).row
    have sz : w.length+(s.length+1+1+1+p)=n := by unfold p; omega
    have el : L+budget s+(l++Q).length+r.length+0 = extra s L U Q := by
      unfold extra
      rw [List.length_append, e, List.length_append]
      omega
    have val : c R w (k+2)+(J+(q-A)+c R (l++Q) (k+1)+c R r (k+1)+0) = q := by
      unfold A at *
      omega
    rw [sz,el,val] at actual
    exact actual
  have m := mixed b.cross b.positive
  have gain := Nat.mul_le_mul b.length b.groups.many
  intro q l u
  apply covers q l
  unfold baseline at u
  rw [Nat.pow_succ,Nat.mul_comm (t^k) t] at u
  omega

/-- Existence of an input template at a specified baseline.
    No assertion about attainable intervals appears in the hypotheses. -/
def CoreAt (n E k span A : Nat) : Prop :=
  ∃ (R : Relation) (w U Q : Word) (t : Nat) (s : Scales) (L J : Nat),
    Template R w U Q k t s L J ∧ w.length+s.length+3 ≤ n ∧
    c R w 2 + extra s L U Q = E ∧ baseline R w U Q k J = A ∧ span ≤ t^(k+1)+width s

theorem CoreAt.covers {n E k span A : Nat} (h : CoreAt n E k span A) :
    Covers (Row n E (k+2)) A (A+span) := by
  obtain ⟨R,w,U,Q,t,s,L,J,b,p,e,a,g⟩ := h
  have h := coreInterval b p
  rw [e,a] at h
  intro q l u
  exact h q l (by omega)

/-- The exchange-path implication of Theorem 11. -/
theorem exchange11 {n E k span steps : Nat} (f : Nat → Nat)
    (cores : ∀ i, i ≤ steps → CoreAt n E k span (f i))
    (change : ∀ i, i < steps → f (i+1) ≤ f i + span + 1) :
    Covers (Row n E (k+2)) (f 0) (f steps+span) :=
  path f steps span change (fun i hi => (cores i hi).covers)

end GP.Rows

-- Join

/- Joins for the second end of a row, equations (21)--(23). -/
namespace GP.Rows
set_option maxHeartbeats 1500000

def shift (a : Nat) (F : Nat → Nat) : Nat → Nat
 | 0 => F 0
 | j+1 => F (j+1) + a*F j

def ext (u : Word) (F : Nat → Nat) : Nat → Nat :=
  u.foldr shift F

def elem (u : Word) := ext u (fun i => if i=0 then 1 else 0)

theorem shiftExt (x : Nat) (u : Word) (F : Nat → Nat) :
    ext (x::u) F = shift x (ext u F) := rfl
theorem elemNext (x : Nat) (u : Word) : elem (x::u) = shift x (elem u) := rfl
@[simp] theorem elemZero (u : Word) : elem u 0 = 1 := by
  induction u with
  | nil => rfl
  | cons x u ih => exact ih

theorem elemStep (a : Nat) (u : Word) (j : Nat) :
    elem (a::u) (j+1) = elem u (j+1) + a*elem u j := rfl

theorem elemRatio (u : Word) (j : Nat) : elem u (j+1) ≤ total id u * elem u j := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons x u ih =>
    have inc : elem u j ≤ elem (x::u) j := by
      cases j with
      | zero => simp
      | succ j => rw [elemStep]; omega
    rw [elemStep,total, Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (by
      rw [← Nat.add_mul,← Nat.add_mul]
      exact Nat.mul_le_mul_left _ inc)

def conv (Z F : Nat → Nat) : Nat → Nat
 | 0 => Z 0 * F 0
 | d+1 => Z (d+1) * F 0 + conv Z (fun i => F (i+1)) d

theorem convStep (Z F : Nat → Nat) (d : Nat) :
    conv Z F (d+1) = Z (d+1) * F 0 + conv Z (fun i => F (i+1)) d := rfl

theorem convShift (a : Nat) (Z F : Nat → Nat) (j : Nat) :
    conv (shift a Z) F (j+1) = conv Z F (j+1) + a * conv Z F j := by
  induction j generalizing F with
  | zero =>
    simp only [conv,shift,Nat.add_mul,Nat.mul_assoc]
    omega
  | succ j ih =>
    rw [conv,shift,ih,convStep Z F,convStep Z F,Nat.add_mul,Nat.mul_add a,
        Nat.mul_assoc a]
    omega

theorem convBase (F : Nat → Nat) (j : Nat) : conv (elem []) F j = F j := by
  induction j generalizing F with
  | zero => simp [conv]
  | succ j ih =>
    rw [conv, ih, show elem [] (j+1) = 0 by rfl,Nat.zero_mul,Nat.zero_add]

theorem convExt (u : Word) (F : Nat → Nat) (j : Nat) :
    ext u F j = conv (elem u) F j := by
  induction u generalizing j with
  | nil => exact (convBase F j).symm
  | cons x u ih =>
    rw [shiftExt,elemNext]
    cases j with
    | zero => rw [shift,ih]; rfl
    | succ j => rw [shift,ih,ih,convShift]

theorem convAdd (Z F G : Nat → Nat) (j : Nat) :
    conv Z (fun i => F i+G i) j = conv Z F j + conv Z G j := by
  induction j generalizing F G with
  | zero => simp [conv,Nat.mul_add]
  | succ j ih =>
    rw [conv,convStep Z F,convStep Z G,Nat.mul_add,ih (fun i => F (i+1)) (fun i => G (i+1))]
    omega

theorem convEq (Z F G : Nat → Nat) (j : Nat) (h : ∀ i, i ≤ j → F i = G i) :
    conv Z F j = conv Z G j := by
  induction j generalizing F G with
  | zero => simp [conv,h 0 (Nat.le_refl _)]
  | succ j ih =>
    rw [conv,convStep Z G,h 0 (by omega)]
    exact congrArg _ (ih _ _ (fun i hi => h (i+1) (by omega)))

/-- Adjoin a part of arbitrary size, complete to the old graph.
    Repeated fresh labels are independent twins. -/
theorem addPart (G : Graph) (a : Nat) : ∃ T : Graph, T.size=G.size+a ∧
    ∀ j, c T.rel T.w j = shift a (c G.rel G.w) j := by
  let x := fresh G.w
  let U := List.replicate a x
  let R := cone G.rel x (fun _ => true)
  have every (y : Nat) (hy : y ∈ U) : y=x := (List.mem_replicate.mp hy).2
  have diff (y : Nat) (hy : y ∈ G.w) : y ≠ x := fun e => outside G.w (show x ∈ G.w from e ▸ hy)
  have independent : Independent R U := by
    intro i hi j hj
    rw [every _ hi,every _ hj,R.irr]
  have conn : Joined R U G.w := by
    intro i hi j hj
    simp [R,cone,every _ hi,diff j hj]
  have keep : Agrees R G.rel G.w := by
    intro i hi j hj
    simp [R,cone,diff i hi,diff j hj]
  refine ⟨⟨R,U++G.w⟩,by simp [Graph.size,U,Nat.add_comm],?_⟩
  intro j
  change c R (U++G.w) j = _
  cases j with
  | zero => rfl
  | succ j =>
    rw [linearCount independent conn, same keep, same keep, shift]
    simp [U]

theorem addOuter (G : Graph) (u : Word) : ∃ T : Graph, T.size=G.size+total id u ∧
    ∀ j, c T.rel T.w j = conv (elem u) (c G.rel G.w) j := by
  induction u with
  | nil => exact ⟨G,rfl,fun j => (convBase _ j).symm⟩
  | cons x u ih =>
    obtain ⟨V,hv,h⟩ := ih
    obtain ⟨T,ht,t⟩ := addPart V x
    refine ⟨T,?_,?_⟩
    · rw [ht,hv,total,Nat.add_assoc]; rfl
    intro j
    rw [t,elemNext]
    cases j with
    | zero => rw [shift,h]; rfl
    | succ j => rw [shift,h,h,convShift]

def J (u : Word) (r e p : Nat) :=
  elem u (p+3) + elem u (p+2) * r + elem u (p+1) * e

/-- Exact, simultaneous realization of the edge equation and (21),
    with p = d-3. -/
theorem join21 (G : Graph) (u : Word) (p : Nat) :
    Row (G.size+total id u) (elem u 2 + elem u 1 * G.size + c G.rel G.w 2) (p+3)
      (J u G.size (c G.rel G.w 2) p + conv (elem u) (fun i => c G.rel G.w (i+3)) p) := by
  obtain ⟨T,sz,h⟩ := addOuter G u
  refine ⟨T,sz,?_,?_⟩
  · rw [h]
    simp [conv,Graph.size,Nat.add_assoc]
  · rw [h,conv,conv,conv,J]
    simp only [c0,c1,Nat.mul_one,Graph.size,Nat.add_assoc]
    rw [show c G.rel G.w (0+1) = G.w.length from c1 G.rel G.w]

end GP.Rows

-- Box

namespace GP.Rows
set_option maxHeartbeats 1500000

def grid (Z b : Nat → Nat) : Nat → Scales
 | 0 => [(Z 0,b 0)]
 | p+1 => (Z (p+1), b 0)::grid Z (fun i => b (i+1)) p

theorem gridWidth (Z b : Nat → Nat) (p : Nat) :
    width (grid Z b p) = conv Z b p := by
  induction p generalizing b with
  | zero => simp [grid,width,conv,Nat.mul_comm]
  | succ p ih => rw [grid,width,ih,conv,Nat.mul_comm (b 0)]

theorem gridSpan (Z b : Nat → Nat) (p : Nat) :
    b 0 * Z p ≤ width (grid Z b p) := by
  cases p <;> simp [grid,width]

theorem gridFit (u : Word) (b : Nat → Nat) (p : Nat)
    (wide : ∀ i, i ≤ p → total id u ≤ b i) : room (grid (elem u) b p) := by
  induction p generalizing b with
  | zero => simp [grid,room,width]
  | succ p ih =>
    rw [grid,room]
    refine ⟨?_,ih _ (fun i hi => wide (i+1) (by omega))⟩
    have d := Nat.le_trans (elemRatio u p) (Nat.mul_le_mul_right _ (wide 1 (by omega)))
    have span : b 1 * elem u p ≤ width (grid (elem u) (fun i => b (i+1)) p) :=
      gridSpan (elem u) (fun i => b (i+1)) p
    omega

def prepend (z : Nat) (D : Nat → Nat) : Nat → Nat
 | 0 => z
 | i+1 => D i

theorem decode (Z b : Nat → Nat) (p : Nat) {e y : Nat} (h : Pick (grid Z b p) e y) :
    ∃ D : Nat → Nat, (∀ i, i ≤ p → D i ≤ b i) ∧ conv Z D p = y := by
  induction p generalizing b e y with
  | zero =>
    rw [grid] at h
    cases h with
    | @cons _ _ _ z _ _ hz tail =>
      cases tail
      exact ⟨fun _ => z,fun i hi => by rw [show i=0 by omega]; exact hz,by simp [conv,Nat.mul_comm]⟩
  | succ p ih =>
    rw [grid] at h
    cases h with
    | @cons _ _ _ z _ _ hz tail =>
      obtain ⟨D,hd,he⟩ := ih _ tail
      refine ⟨prepend z D,?_,?_⟩
      · intro i hi
        cases i with | zero => exact hz | succ i => exact hd i (by omega)
      · rw [conv,show (fun i => prepend z D (i+1))=D from rfl,he,prepend,Nat.mul_comm (Z _)]

/-- The box hypothesis (23) is deliberately kept separate from the
    graph-theoretic implication. b 0 is the extra triangle range. -/
def Inner (r e p n : Nat) (b : Nat → Nat) :=
  ∀ D : Nat → Nat, (∀ i, i ≤ p → D i ≤ b i) →
    ∃ G : Graph, G.size = r ∧ c G.rel G.w 2 = e ∧
      ∀ i, i ≤ p → c G.rel G.w (i+3) = n + D i

def start (u : Word) (r e p n : Nat) := J u r e p + conv (elem u) (fun _ => n) p

theorem boxInterval (u : Word) (r e p n : Nat) (b : Nat → Nat)
    (wide : ∀ i, i ≤ p → total id u ≤ b i) (inner : Inner r e p n b) :
    Covers (Row (r+total id u) (elem u 2 + elem u 1 * r + e) (p+3))
      (start u r e p n) (start u r e p n + b 0 * elem u p) := by
  intro q l h
  have bound := gridSpan (elem u) b p
  obtain ⟨cost,sel⟩ := digits (gridFit u b p wide) (q-start u r e p n) (by omega)
  obtain ⟨D,hd,val⟩ := decode _ _ _ sel
  obtain ⟨G,sz,edges,hg⟩ := inner D hd
  have real := join21 G u p
  have eq := convEq (elem u) (fun i => c G.rel G.w (i+3)) (fun i => n + D i) p hg
  rw [sz,edges,eq,convAdd _ (fun _ => n) D, val, ← Nat.add_assoc] at real
  unfold start at l
  unfold start at real
  rw [Nat.add_sub_of_le l] at real
  exact real

/-- Exact row-level implication of Theorem 12 from a sequence of
    eligible cores and the simultaneous prescription in (23). -/
theorem merge12 {n E p r e span steps : Nat} (u : Word) (b f : Nat → Nat)
    (size : r+total id u = n) (edges : elem u 2 + elem u 1 * r + e = E)
    (wide : ∀ i, i ≤ p → total id u ≤ b i) (inner : Inner r e p n b)
    (cores : ∀ i, i ≤ steps → CoreAt n E (p+1) span (f i))
    (change : ∀ i, i < steps → f (i+1) ≤ f i + span + 1)
    (touch : f 0 ≤ start u r e p n + b 0 * elem u p + 1) :
    Covers (Row n E (p+3)) (start u r e p n) (f steps + span) := by
  have low := boxInterval u r e p n b wide inner
  rw [size,edges] at low
  exact meet low (exchange11 f cores change) touch

end GP.Rows

-- Pieces

namespace GP.Rows
set_option maxHeartbeats 1500000

theorem relabel (R S : Relation) (f : Nat → Nat)
    (e : ∀ i j, S.edge (f i) (f j) = R.edge i j)
    (w : Word) (k : Nat) : c S (w.map f) k = c R w k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    induction w with
    | nil => rfl
    | cons x w hw =>
      rw [List.map_cons,cons,cons R,hw,List.filter_map]
      simp only [Function.comp_def,e,ih]

theorem disjoint (R : Relation) (u v : Word) (k : Nat)
    (none : ∀ x ∈ u, ∀ y ∈ v, R.edge x y = false) :
    c R (u++v) (k+1) = c R u (k+1) + c R v (k+1) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    have f : v.filter (R.edge x) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by rw [none x (by simp) y hy]; decide)
    rw [List.cons_append,cons,cons R x u,List.filter_append,f,List.append_nil,
      ih (fun a ha => none a (by simp [ha]))]
    omega

theorem union (A D : Graph) (k : Nat) :
    c (A.join D).rel (A.join D).w (k+1) = c A.rel A.w (k+1) + c D.rel D.w (k+1) := by
  let R := sep A.rel D.rel
  have l (i j : Nat) : R.edge (left i) (left j) = A.rel.edge i j := by
    simp only [R,left,sep]
    rw [show 2*i%2=0 by omega,show 2*j%2=0 by omega,show 2*i/2=i by omega,show 2*j/2=j by omega]
    simp
  have r (i j : Nat) : R.edge (right i) (right j) = D.rel.edge i j := by
    simp only [R,right,sep]
    rw [show (2*i+1)%2=1 by omega,show (2*j+1)%2=1 by omega,show (2*i+1)/2=i by omega,
      show (2*j+1)/2=j by omega]
    simp
  have off : ∀ x ∈ A.w.map left, ∀ y ∈ D.w.map right, R.edge x y = false := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    simp [R,left,right,sep,show 2*i%2=0 by omega,show (2*j+1)%2=1 by omega]
  change c R (A.w.map left ++ D.w.map right) (k+1) = _
  rw [disjoint R _ _ k off,relabel A.rel R left l,relabel D.rel R right r]

theorem unionSize (A D : Graph) : (A.join D).size = A.size + D.size := by
  simp [Graph.join,Graph.size]

/-- Balanced complete j-partite blocks. -/
theorem piece (j a : Nat) :
    ∃ G : Graph, G.size = j*a ∧ c G.rel G.w j = a^j ∧ ∀ i, j < i → c G.rel G.w i = 0 := by
  induction j with
  | zero =>
    refine ⟨Graph.empty,by simp [Graph.empty,Graph.size],rfl,?_⟩
    intro i hi
    cases i with | zero => omega | succ i => rfl
  | succ j ih =>
    obtain ⟨G,sz,cnt,no⟩ := ih
    obtain ⟨T,ts,f⟩ := addPart G a
    refine ⟨T,by rw [ts,sz,Nat.succ_mul],?_,?_⟩
    · rw [f,shift,no _ (by omega),cnt,Nat.zero_add,Nat.pow_succ,Nat.mul_comm]
    · intro i hi
      cases i with
      | zero => omega
      | succ i => rw [f,shift,no _ (by omega),no _ (by omega),Nat.mul_zero]

theorem copies (j a b : Nat) (jp : 0 < j) : ∃ G : Graph, G.size = b*(j*a) ∧
    c G.rel G.w j = b*a^j ∧ ∀ i, j < i → c G.rel G.w i = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    induction b with
    | zero =>
      refine ⟨Graph.empty,by simp [Graph.empty,Graph.size],by rw [Nat.zero_mul]; rfl,?_⟩
      intro i hi
      cases i with | zero => omega | succ i => rfl
    | succ b ih =>
      obtain ⟨A,sa,ca,na⟩ := ih
      obtain ⟨D,sd,cd,nd⟩ := piece (j+1) a
      refine ⟨A.join D,by rw [unionSize,sa,sd,Nat.succ_mul b],by rw [union,ca,cd,Nat.succ_mul],?_⟩
      intro i hi
      cases i with
      | zero => omega
      | succ i => rw [union,na _ hi,nd _ hi]

def cost (j h : Nat) := (2^j-1)*j*(2^h-1)

/-- Exact base-2^j construction with an explicit vertex budget. -/
theorem powers (j h q : Nat) (jp : 0 < j) (hq : q < (2^h)^j) :
    ∃ G : Graph, G.size ≤ cost j h ∧ c G.rel G.w j = q ∧ ∀ i, j < i → c G.rel G.w i = 0 := by
  induction h generalizing q with
  | zero =>
    simp at hq
    obtain ⟨G,sz,cnt,no⟩ := copies j 1 0 jp
    exact ⟨G,by simp [sz],by simp [cnt]; omega,no⟩
  | succ h ih =>
    let a := 2^h
    have pos : 0 < a^j := Nat.pow_pos (Nat.pow_pos (by decide))
    have hb : q/a^j < 2^j := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_pow] at hq
      exact hq
    obtain ⟨A,sa,ca,na⟩ := ih (q%a^j) (Nat.mod_lt _ pos)
    obtain ⟨D,sd,cd,nd⟩ := copies j a (q/a^j) jp
    refine ⟨A.join D,?_,?_,?_⟩
    · have le := Nat.mul_le_mul_right (j*a) (show q/a^j ≤ 2^j-1 by omega)
      have rec : cost j (h+1) = cost j h + (2^j-1)*(j*a) := by
        have hp : 0 < 2^h := Nat.pow_pos (by decide)
        unfold cost
        rw [Nat.pow_succ,show 2^h*2-1=2^h-1+a by unfold a; omega,Nat.mul_add, Nat.mul_assoc (2^j-1) j a]
      rw [unionSize,sd,rec]
      exact Nat.add_le_add sa le
    · have eq := Nat.mod_add_div q (a^j)
      rw [Nat.mul_comm] at eq
      cases j with
      | zero => omega
      | succ j => rw [union,ca,cd]; exact eq
    · intro i hi
      cases i with
      | zero => omega
      | succ i => rw [union,na _ hi,nd _ hi]
end GP.Rows

-- Packing

namespace GP.Rows
set_option maxHeartbeats 1500000

/-- Left side has x vertices. Each right vertex sees an initial segment. -/
def rectangle (x e i : Nat) := if i < x then 0 else min x (e-(i-x)*x)

theorem noLeft (x e a : Nat) (h : a ≤ x) : c (edges (rectangle x e)) (desc a) 2 = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [addNext,ih (by omega),c1,descLen]
    simp [rectangle,show a<x by omega]

theorem rectangleCount (x y e : Nat) :
    c (edges (rectangle x e)) (desc (x+y)) 2 = min e (y*x) ∧
    ∀ j, 3 ≤ j → c (edges (rectangle x e)) (desc (x+y)) j = 0 := by
  induction y with
  | zero =>
    have h := noLeft x e x (Nat.le_refl x)
    refine ⟨by simpa using h,?_⟩
    intro j hj
    cases j with | zero => omega | succ i => exact noEdges _ h i (by omega)
  | succ y ih =>
    have reach : min (x+y) (rectangle x e (x+y)) = min x (e-y*x) := by
      unfold rectangle
      rw [if_neg (show ¬x+y < x by omega),show x+y-x=y by omega]
      omega
    rw [← Nat.add_assoc]
    constructor
    · rw [addNext,ih.1,c1,descLen,reach,Nat.succ_mul]
      omega
    · intro j hj
      cases j with
      | zero => omega
      | succ i =>
        rw [addNext,ih.2 _ hj,reach]
        cases i with
        | zero => omega
        | succ k => rw [noEdges _ (noLeft x e _ (by omega)) k (by omega)]

theorem filler (v e : Nat) (h : 4*e ≤ v*v) :
    ∃ G : Graph, G.size = v ∧ c G.rel G.w 2 = e ∧ ∀ j, 3 ≤ j → c G.rel G.w j = 0 := by
  let x := v/2
  let y := v-x
  have split : x+y=v := by unfold y x; omega
  have fits : e ≤ y*x := by
    rw [← split] at h
    rcases (show y=x ∨ y=x+1 by unfold y x; omega) with he|he
    · rw [he,Nat.add_mul,Nat.mul_add] at h
      rw [he]
      omega
    · have eq : (x+y)*(x+y) = 4*(y*x)+1 := by
        simp only [he, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
  obtain ⟨a,b⟩ := rectangleCount x y e
  rw [Nat.min_eq_left fits] at a
  exact ⟨⟨edges (rectangle x e),desc (x+y)⟩,(descLen _).trans split,a,b⟩

/-- Budget for orders i+3 through i+2+len. -/
def reserve (h : Nat → Nat) (i : Nat) : Nat → Nat
 | 0 => 0
 | l+1 => reserve h (i+1) l + cost (i+3) (h i)

def Fits (h b : Nat → Nat) (n i : Nat) : Nat → Prop
 | 0 => True
 | l+1 => n + b i < (2^(h i))^(i+3) ∧ B (reserve h (i+1) l) (i+3) ≤ n ∧ Fits h b n (i+1) l

theorem descend (h b D : Nat → Nat) (n i l : Nat) (fit : Fits h b n i l)
    (bound : ∀ j, i ≤ j → j < i+l → D j ≤ b j) :
    ∃ G : Graph, G.size ≤ reserve h i l ∧
      ∀ j, i ≤ j → j < i+l → c G.rel G.w (j+3) = n + D j := by
  induction l generalizing i with
  | zero => exact ⟨Graph.empty,Nat.le_refl _,by intros;omega⟩
  | succ l ih =>
    rw [Fits] at fit
    obtain ⟨A,sa,ha⟩ := ih (i+1) fit.2.2 (fun j lo hi => bound j (by omega) (by omega))
    have capA : c A.rel A.w (i+3) ≤ n :=
      Nat.le_trans (cap A.rel A.w _) (Nat.le_trans (mono sa _) fit.2.1)
    have hD := bound i (by omega) (by omega)
    have lim := fit.1
    obtain ⟨T,st,ct,nt⟩ := powers (i+3) (h i) (n+D i-c A.rel A.w (i+3)) (by omega) (by omega)
    refine ⟨A.join T,?_,?_⟩
    · rw [unionSize,reserve]; exact Nat.add_le_add sa st
    intro j lo hi
    rw [union]
    by_cases hj : j = i
    · subst j
      exact ct ▸ Nat.add_sub_of_le (Nat.le_trans capA (Nat.le_add_right _ _))
    · rw [ha j (by omega) (by omega),nt _ (by omega),Nat.add_zero]

/-- A purely numerical certificate for the simultaneous targets. -/
structure Capacity (r e p n : Nat) (b h : Nat → Nat) : Prop where
  fits : Fits h b n 0 (p+1)
  order : reserve h 0 (p+1) ≤ r
  edges : B (reserve h 0 (p+1)) 2 ≤ e
  spare : 4*e ≤ (r-reserve h 0 (p+1))*(r-reserve h 0 (p+1))

theorem inner23 {r e p n : Nat} {b h : Nat → Nat} (C : Capacity r e p n b h) :
    Inner r e p n b := by
  intro D hb
  obtain ⟨A,sz,counts⟩ := descend h b D n 0 (p+1) C.fits (fun j _ hj => hb j (by omega))
  have smallA := Nat.le_trans sz C.order
  have fe := Nat.le_trans (cap A.rel A.w 2) (Nat.le_trans (mono sz _) C.edges)
  have size := Nat.sub_le_sub_left sz r
  have fill := Nat.le_trans C.spare (Nat.mul_le_mul size size)
  obtain ⟨T,st,et,nt⟩ := filler (r-A.size) (e-c A.rel A.w 2) (by omega)
  refine ⟨A.join T,by rw [unionSize,st,Nat.add_sub_of_le smallA],?_,?_⟩
  · rw [union,et,Nat.add_sub_of_le fe]
  intro j hj
  rw [union,counts j (by omega) (by omega),nt _ (by omega),Nat.add_zero]

end GP.Rows

-- Accounting

namespace GP.Rows
set_option maxHeartbeats 1500000

def Hull (n d E q : Nat) := ∃ l u, Row n E d l ∧ Row n E d u ∧ l ≤ q ∧ q ≤ u

noncomputable def M (n d : Nat) :=
  sum (fun E => sum (fun q => flag (Row n E d q)) (B n d+1)) (B n 2+1)
noncomputable def F (n d : Nat) :=
  sum (fun E => sum (fun q => flag (Hull n d E q)) (B n d+1)) (B n 2+1)

theorem sumAdd (f g : Nat → Nat) (m : Nat) :
    sum f m + sum g m = sum (fun i => f i + g i) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sum]; omega

theorem sumEq {f g : Nat → Nat} (m : Nat) (e : ∀ i, f i=g i) : sum f m = sum g m := by
  rw [funext e]

theorem partition (n d E q : Nat) :
    flag (Row n E d q) + flag (Missing n d E q) = flag (Hull n d E q) := by
  by_cases h : Row n E d q
  · have m : ¬Missing n d E q := fun o => o.1 h
    have a : Hull n d E q := ⟨q,q,h,h,by omega,by omega⟩
    rw [yes h,no m,yes a]
  · rw [no h,Nat.zero_add]
    by_cases a : Hull n d E q
    · have m : Missing n d E q := by
        obtain ⟨l,u,r,t,lo,up⟩ := a
        have en : l ≠ q := fun he => h (he ▸ r)
        have gn : u ≠ q := fun he => h (he ▸ t)
        exact ⟨h,l,u,r,t,by omega,by omega⟩
      rw [yes a,yes m]
    · have m : ¬Missing n d E q := by
        rintro ⟨_,l,u,r,t,lo,up⟩
        exact a ⟨l,u,r,t,by omega,by omega⟩
      rw [no a,no m]

theorem exactCount (n d : Nat) : M n d + H n d = F n d := by
  unfold M H F holes
  rw [sumAdd]
  apply sumEq
  intro E
  rw [sumAdd]
  exact sumEq _ (partition n d E)

/-- A and D may even be reversed, as in an empty trimmed row. -/
def Window (n d E L U : Nat) :=
  ∃ A D, Covers (Row n E d) A D ∧
    ∀ q, Row n E d q → A ≤ q+L ∧ q ≤ D+U

theorem windowBound {n d E L U : Nat} (h : Window n d E L U) : holes n d E ≤ L+U := by
  obtain ⟨A,D,cov,ends⟩ := h
  have aux (m : Nat) : sum (fun q => flag (Missing n d E q)) m ≤
      min L (m-(A-L)) + min U (m-(D+1)) := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [sum]
      by_cases x : Missing n d E m
      · rw [yes x]
        obtain ⟨neg,l,u,r,t,lo,up⟩ := x
        have a := (ends l r).1
        have b := (ends u t).2
        have c : ¬(A ≤ m ∧ m ≤ D) := fun hyp => neg (cov m hyp.1 hyp.2)
        omega
      · rw [no x]
        omega
  unfold holes
  exact Nat.le_trans (aux _) (Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _))

/-- The arithmetic content of the exact join correction in Proposition 14.
    Signed R is represented by Rplus - Rminus, with no truncation. -/
theorem offset14 (u : Word) (a b e p Rplus Rminus : Nat)
    (edges : a*b + Rminus = e + Rplus) :
    elem (a::b::u) (p+3) + Rminus*elem u (p+1) =
      J u (a+b) e p + Rplus*elem u (p+1) := by
  have h := congrArg (fun z => z*elem u (p+1)) edges
  simp only [Nat.add_mul,Nat.mul_assoc] at h
  unfold J
  rw [elemStep,elemStep,elemStep, Nat.mul_add a, Nat.mul_add (elem u (p+2)),
      Nat.mul_comm (elem u (p+2)) a, Nat.mul_comm (elem u (p+2)) b, Nat.mul_comm (elem u (p+1)) e]
  rw [show p+2+1=p+3 by rfl, show p+1+1=p+2 by rfl]
  omega

/-- A numerical lower-end certificate, using no graph realization oracle. -/
structure LowerData (n E p : Nat) where
  r : Nat
  e : Nat
  u : Word
  b : Nat → Nat
  h : Nat → Nat
  size : r+total id u = n
  edges : elem u 2 + elem u 1*r + e = E
  wide : ∀ i, i ≤ p → total id u ≤ b i
  capacity : Capacity r e p n b h

def LeftEnd (n E p lo A : Nat) : Prop :=
  A = lo ∨ ∃ D : LowerData n E p, A = start D.u D.r D.e p n ∧ lo ≤ A+D.b 0*elem D.u p+1

/-- A certificate for a single row. The hypotheses here are budget,
    endpoint and core conditions, with no interval claim assumed. -/
def Certified (n E p L U : Nat) : Prop :=
  ∃ (span steps : Nat) (f : Nat → Nat) (A : Nat),
    (∀ i, i ≤ steps → CoreAt n E (p+1) span (f i)) ∧
    (∀ i, i < steps → f (i+1) ≤ f i + span + 1) ∧ LeftEnd n E p (f 0) A ∧
    ∀ q, Row n E (p+3) q → A ≤ q+L ∧ q ≤ f steps+span+U

theorem Certified.window {n E p L U : Nat} (c : Certified n E p L U) : Window n (p+3) E L U := by
  obtain ⟨span,steps,f,A,cores,change,left,ends⟩ := c
  refine ⟨A,f steps+span,?_,ends⟩
  rcases left with rfl | ⟨D,rfl,touch⟩
  · exact exchange11 f cores change
  · exact merge12 D.u D.b f D.size D.edges D.wide (inner23 D.capacity) cores change touch

/-- The exact finite accounting behind (19). X bounds the number
    of excluded rows, V bounds their individual cost. -/
theorem upper19 {n p L U X V : Nat} (bad : Nat → Prop)
    (count : sum (fun E => flag (bad E)) (B n 2+1) ≤ X)
    (rare : ∀ E, E ≤ B n 2 → bad E → holes n (p+3) E ≤ V)
    (usual : ∀ E, E ≤ B n 2 → ¬bad E → Certified n E p L U) :
    H n (p+3) ≤ (B n 2+1)*(L+U)+X*V := by
  have aux (m : Nat) (hm : m ≤ B n 2+1) :
      sum (holes n (p+3)) m ≤ m*(L+U)+sum (fun E => flag (bad E)) m * V := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      have rec := ih (by omega)
      rw [sum,Nat.succ_mul, sum, Nat.add_mul]
      by_cases g : bad m
      · rw [yes g, Nat.one_mul]
        have := rare m (by omega) g
        omega
      · rw [no g,Nat.zero_mul]
        have := windowBound (usual m (by omega) g).window
        omega
  exact Nat.le_trans (aux _ (Nat.le_refl _)) (Nat.add_le_add_left (Nat.mul_le_mul_right V count) _)

/-- Finite form of the passage from (26) and the upper bound in
    (19) to (18), in units scaled by any nonnegative integer D. -/
theorem second18 {n d D target correction err loss : Nat}
    (upper : H n d ≤ loss)
    (fl : target ≤ D*F n d+correction+err)
    (fu : D*F n d+correction ≤ target+err) :
    target ≤ D*M n d+correction+(err+D*loss) ∧
    D*M n d+correction ≤ target+err := by
  rw [← exactCount, Nat.mul_add] at fl fu
  have := Nat.mul_le_mul_left D upper
  omega

end GP.Rows

-- Swap

namespace GP.Rows
set_option maxHeartbeats 1500000

/-- Two ordered graphs agree except for the first edge, which was
    inserted into the first graph. -/
structure Insert (R S : Relation) (x y : Nat) (w : Word) : Prop where
  on : R.edge x y = true
  off : S.edge x y = false
  left : Agrees R S (x::w)
  right : Agrees R S (y::w)

/-- Exact edge derivative: the gain in K_{k+2} equals the number
    of K_k in the common neighborhood of the two ends. -/
theorem derivative {R S : Relation} {x y : Nat} {w : Word} (h : Insert R S x y w)
    (k : Nat) :
    c R (x::y::w) (k+2) = c S (x::y::w) (k+2) +
      c R ((w.filter (R.edge x)).filter (R.edge y)) k := by
  have f : w.filter (R.edge x) = w.filter (S.edge x) :=
    List.filter_congr (fun z hz => h.left x (by simp) z (by simp [hz]))
  have a : Agrees R S (w.filter (R.edge x)) := by
    intro i hi j hj
    exact h.left i (List.mem_cons_of_mem _ (List.mem_filter.mp hi).1)
      j (List.mem_cons_of_mem _ (List.mem_filter.mp hj).1)
  rw [cons,cons S,List.filter_cons,List.filter_cons,h.on,h.off]
  simp only [if_true,Bool.false_eq_true,if_false]
  rw [cons R y _ k, same h.right,same a (k+1),← f]
  omega

/-- Permutations can place the edited pair first at each step. -/
def Adds (G F : Graph) :=
  ∃ (x y : Nat) (w : Word), G.w.Perm (x::y::w) ∧ F.w.Perm (x::y::w) ∧ Insert G.rel F.rel x y w

theorem Adds.effect {G F : Graph} (a : Adds G F) (k : Nat) :
    c F.rel F.w (k+2) ≤ c G.rel G.w (k+2) ∧
    c G.rel G.w (k+2) ≤ c F.rel F.w (k+2) + B (G.size-2) k := by
  obtain ⟨x,y,w,p,q,h⟩ := a
  have size : G.size-2 = w.length := by
    unfold Graph.size
    rw [p.length_eq,List.length_cons,List.length_cons]
    omega
  have le := Nat.le_trans (List.length_filter_le (G.rel.edge y) (w.filter (G.rel.edge x)))
    (List.length_filter_le (G.rel.edge x) w)
  have bd := Nat.le_trans (cap G.rel _ k) (mono le k)
  rw [perm G.rel p,perm F.rel q,derivative h,size]
  omega

def Swap (G D : Graph) := ∃ F : Graph, Adds G F ∧ Adds D F

theorem swapBound {G D : Graph} (s : Swap G D) (k : Nat) :
    c D.rel D.w (k+2) ≤ c G.rel G.w (k+2) + B (D.size-2) k := by
  obtain ⟨F,u,v⟩ := s
  exact Nat.le_trans (v.effect k).2 (Nat.add_le_add_right (u.effect k).1 _)

/-- Genuine edge exchanges in baseline graphs imply coverage. -/
theorem graphExchange {n E k span steps : Nat} (G : Nat → Graph)
    (cores : ∀ i, i ≤ steps → CoreAt n E k span (c (G i).rel (G i).w (k+2)))
    (swap : ∀ i, i < steps → Swap (G i) (G (i+1)))
    (width : ∀ i, i < steps → B ((G (i+1)).size-2) k ≤ span+1) :
    Covers (Row n E (k+2)) (c (G 0).rel (G 0).w (k+2))
      (c (G steps).rel (G steps).w (k+2)+span) := by
  apply exchange11 (fun i => c (G i).rel (G i).w (k+2)) cores
  intro i hi
  have jump := swapBound (swap i hi) k
  have fit := width i hi
  omega

theorem sumSingle (f : Nat → Nat) {i m : Nat} (lt : i < m) : f i ≤ sum f m := by
  apply Nat.le_trans _ (sumMono f lt)
  change f i ≤ sum f (i+1)
  rw [sum]; omega

/-- A concrete threshold for the strict inequality on the right in Theorem 12. -/
theorem strict12 {n k : Nat} (pk : 2 ≤ k) (hn : 2*k+6 ≤ n) : M n (k+1) < F n (k+1) := by
  let a := 2*k+4
  let r := k+1
  have hn' : a+2 ≤ n := by unfold a;omega
  have ra : 2*r+2 ≤ a := by unfold a r;omega
  have kr : k ≤ r := by unfold r;omega
  have low := rowHoles pk kr ra hn'
  have br : B (r-1) (k-1) ≥ 2 := by
    have q : r-1=k := by unfold r;omega
    have bin : B k (k-1) = B (k-1) (k-1) + B (k-1) (k-2) := by
      simpa only [show k-1+1=k by omega,show k-2+1=k-1 by omega] using pascal (k-1) (k-2)
    have z := mono (show k-2 ≤ k-1 by omega) (k-2)
    rw [diag] at z
    rw [q,bin,diag]
    omega
  have row := (proposition13 pk kr ra hn').2.2.1
  obtain ⟨G,sz,e,_⟩ := row
  have le : B a 2 + r ≤ B n 2 := by rw [← e,← sz]; exact cap G.rel G.w 2
  have pos : 0 < H n (k+1) :=
    Nat.lt_of_lt_of_le (by omega : 0 < holes n (k+1) (B a 2 + r))
      (sumSingle _ (show B a 2 + r < B n 2+1 by omega))
  rw [← exactCount]
  omega

end GP.Rows

-- Scale

/- Exact finite form of the two error scales in Theorem 12.
   Avoid real roots, logarithms and asymptotic notation in the kernel. -/
namespace GP.Rows
set_option maxHeartbeats 1500000

theorem harmonic (W l : Nat) :
    sum (fun i => W/(i+1)) (2^l) ≤ (l+1)*W := by
  induction l with
  | zero => simp [sum]
  | succ l ih =>
    let m := 2^l
    have le : sum (fun i => W/(m+i+1)) m ≤ m*(W/m) := by
      rw [← sumConst]
      apply sumLe
      intro i _
      have pos : 0 < m := Nat.pow_pos (by decide)
      apply (Nat.le_div_iff_mul_le pos).mpr
      exact Nat.le_trans (Nat.mul_le_mul_left _ (show m ≤ m+i+1 by omega)) (Nat.div_mul_le_self _ _)
    have cap : m*(W/m) ≤ W := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    rw [Nat.pow_succ,Nat.mul_two,sumSpan,Nat.succ_mul (l+1)]
    exact Nat.add_le_add ih (Nat.le_trans le cap)

def exceptional (tail : Nat → Prop) (band : Nat → Nat → Prop) (S E : Nat) :=
  tail E ∨ ∃ i, i < S ∧ band i E

theorem unionBound (tail : Nat → Prop) (band : Nat → Nat → Prop) (S M W : Nat)
    (ht : sum (fun E => flag (tail E)) M ≤ W)
    (hs : ∀ i, i < S → sum (fun E => flag (band i E)) M ≤ W/(i+1)) :
    sum (fun E => flag (exceptional tail band S E)) M ≤ W+sum (fun i => W/(i+1)) S := by
  induction S with
  | zero =>
    simp only [exceptional,Nat.not_lt_zero,false_and,exists_false,or_false,sum,Nat.add_zero]
    exact ht
  | succ S ih =>
    have prev := ih (fun i hi => hs i (by omega))
    have part := hs S (by omega)
    rw [sum,← Nat.add_assoc]
    apply Nat.le_trans _ (Nat.add_le_add prev part)
    rw [sumAdd]
    apply sumLe
    intro E _
    by_cases h : exceptional tail band (S+1) E
    · rw [yes h]
      have alt : exceptional tail band S E ∨ band S E := by
        rcases h with t | ⟨i,hi,e⟩
        · exact Or.inl (Or.inl t)
        by_cases q : i=S
        · exact Or.inr (q ▸ e)
        exact Or.inl (Or.inr ⟨i,by omega,e⟩)
      rcases alt with a|a <;> rw [yes a] <;> omega
    · rw [no h];omega

/-- An arithmetic bound for the rows removed near Turan densities.
    W can absorb endpoint and integer-rounding constants. -/
theorem discarded (tail : Nat → Prop) (band : Nat → Nat → Prop) (S M W l : Nat)
    (scale : S ≤ 2^l) (ht : sum (fun E => flag (tail E)) M ≤ W)
    (hs : ∀ i, i < S → sum (fun E => flag (band i E)) M ≤ W/(i+1)) :
    sum (fun E => flag (exceptional tail band S E)) M ≤ (l+2)*W := by
  have b := unionBound tail band S M W ht hs
  have h := Nat.le_trans (sumMono _ scale) (harmonic W l)
  rw [Nat.succ_mul (l+1) W]
  omega

/-- For d=p+3 take s near n^(1/3), m near n^(1/(d-1)), and
    l of order log n. The two displayed components then have orders
    n^(d+1-1/(d-1)) and n^(d+2/3) log n. All assumptions on
    endpoint errors and on the number of exceptions are explicit. -/
theorem scales12 {n p s m l C : Nat} (tail : Nat → Prop) (band : Nat → Nat → Prop)
    (hn : 1 ≤ n) (scale : s ≤ 2^l)
    (ht : sum (fun E => flag (tail E)) (B n 2+1) ≤ C*n*s^2)
    (hs : ∀ i, i < s → sum (fun E => flag (band i E)) (B n 2+1) ≤ (C*n*s^2)/(i+1))
    (rare : ∀ E, E ≤ B n 2 → exceptional tail band s E → holes n (p+3) E ≤ C*n^(p+2))
    (usual : ∀ E, E ≤ B n 2 → ¬exceptional tail band s E →
      Certified n E p (C*n^(p+1)*s) (C*n^(p+1)*m^(p+1))) :
    H n (p+3) ≤ C*n^(p+3)*(s+m^(p+1)) + C*C*n^(p+3)*s^2*(l+2) := by
  have count := discarded tail band s (B n 2+1) (C*n*s^2) l scale ht hs
  have h := upper19 _ count rare usual
  have order : B n 2+1 ≤ n*n := by have := tri n; omega
  apply Nat.le_trans h
  apply Nat.add_le_add
  · apply Nat.le_trans (Nat.mul_le_mul_right _ order)
    apply Nat.le_of_eq
    rw [← Nat.mul_add, Nat.pow_succ n (p+2), Nat.pow_succ n (p+1)]
    ac_rfl
  · apply Nat.le_of_eq
    rw [Nat.pow_succ n (p+2)]
    ac_rfl

end GP.Rows

-- Examples

namespace GP.Rows.Examples
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- K_{5,5} and four extra edges from the last vertex of the first part. -/
def R : Relation where
  edge x y := decide (x ≠ y ∧ ((x < 5 ∧ 4 ≤ y) ∨ (y < 5 ∧ 4 ≤ x)))
  sym x y := by simp only [ne_comm (a:=x) (b:=y),or_comm]
  irr x := by simp

def U : Word := [0,1,2,3,4]
def Q : Word := [5,6,7,8,9]
def w : Word := U++Q
def scales : Scales := [(3,2),(1,2)]

theorem av (u : Word) (h : w.filter (fun y => decide (y ∈ u)) = u) : Available w u :=
  ⟨fun y => decide (y ∈ u),by rw [h]⟩

theorem ind (u : Word) (h : ∀ i ∈ u, i < 4) : Independent R u := by
  intro i hi j hj
  have := h i hi
  have := h j hj
  simp [R,show ¬4 ≤ i by omega,show ¬4 ≤ j by omega]

theorem cross (u v : Word) (l : ∀ i ∈ u, i < 5) (g : ∀ j ∈ v, 5 ≤ j) :
    Joined R u v := by
  intro i hi j hj
  have := l i hi
  have := g j hj
  simp [R,show i ≠ j by omega,show i < 5 by omega,show 4 ≤ j by omega]

theorem d1 : Digit R w 1 1 2 1 0 := by
  refine ⟨[5],rfl,rfl,rfl,?_⟩
  intro z hz
  have a : z=0 ∨ z=1 ∨ z=2 := by omega
  rcases a with rfl|rfl|rfl
  · exact ⟨[],rfl,ind _ (by simp),cross _ _ (by simp) (by simp),av _ (by decide)⟩
  · exact ⟨[0],rfl,ind _ (by simp),cross _ _ (by simp) (by simp),av _ (by decide)⟩
  · exact ⟨[0,1],rfl,ind _ (by simp),cross _ _ (by simp) (by simp),av _ (by decide)⟩

theorem d3 : Digit R w 1 3 2 3 0 := by
  refine ⟨[5,6,7],rfl,rfl,rfl,?_⟩
  intro z hz
  have a : z=0 ∨ z=1 ∨ z=2 := by omega
  rcases a with rfl|rfl|rfl
  · exact ⟨[],rfl,ind _ (by simp),cross _ _ (by simp) (by simp),av _ (by decide)⟩
  · exact ⟨[0],rfl,ind _ (by simp),cross _ _ (by simp) (by simp),av _ (by decide)⟩
  · exact ⟨[0,1],rfl,ind _ (by simp),cross _ _ (by simp) (by simp),av _ (by decide)⟩

theorem comp : Pool R w 4 := by
  intro z hz
  have a : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl
  · exact ⟨[],rfl,ind _ (by simp),av _ (by decide)⟩
  · exact ⟨[0],rfl,ind _ (by simp),av _ (by decide)⟩
  · exact ⟨[0,1],rfl,ind _ (by simp),av _ (by decide)⟩
  · exact ⟨[0,1,2],rfl,ind _ (by simp),av _ (by decide)⟩
  · exact ⟨[0,1,2,3],rfl,ind _ (by simp),av _ (by decide)⟩

theorem allowed (l r : Word) (e : U=l++r) : Available w (l++Q) ∧ Available w r := by
  have halves (i : Nat) (hi : i ≤ 5) : Available w (U.take i ++ Q) ∧ Available w (U.drop i) := by
    have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨av _ (by decide),av _ (by decide)⟩
  have size := congrArg List.length e
  rw [List.length_append,show U.length=5 by rfl] at size
  have both := halves l.length (by omega)
  rw [e,List.take_left,List.drop_left] at both
  exact both

theorem data : Template R w U Q 1 5 scales 4 0 where
  positive := by decide
  bank := Bank.next d3 (Bank.next d1 Bank.nil)
  pool := comp
  fit := by simp [room,width,scales]
  length := by decide
  cross := cross _ _ (by simp [U]) (by simp [Q])
  groups := Groups.more (u:=Q) (v:=[]) (by decide) (by simp [Joined]) Groups.empty
  wide := by decide
  allowed := allowed

/-- A nonempty example with f nonlinear. All 34 targets use exactly
    15 vertices, exactly 47 edges, and triangles counted as subsets. -/
theorem triangleInterval : Covers (Row 15 47 3) 24 57 := by
  have h := coreInterval data (n:=15) (by decide)
  have e : c R w 2 + extra scales 4 U Q = 47 := by decide
  have a : baseline R w U Q 1 0 = 24 := by decide
  rw [e,a] at h
  exact h

theorem bPow (n k : Nat) : B n k ≤ n^k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      have t := point n k
      have g := Nat.mul_le_mul_right (B (n+1) (k+1)) (show 1 ≤ k+1 by omega)
      rw [Nat.one_mul,t] at g
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.le_trans g (Nat.mul_le_mul_left _ (Nat.le_trans (ih n) (Nat.pow_le_pow_left (by omega) _)))


/-- A numerical test of two simultaneous coordinates, without constructing
    or enumerating graphs of order 2^95 during verification. -/
def b (i : Nat) := if i=0 then 2^193-2^96 else 2^96
def h (i : Nat) := if i=0 then 65 else 25

theorem concrete : Capacity (2^95) (2^187) 1 (2^96) b h where
  fits := by
    refine ⟨by decide,?_,by decide,?_,trivial⟩
    · exact Nat.le_trans (bPow _ _) (by decide)
    · exact Nat.le_trans (bPow _ _) (by decide)
  order := by decide
  edges := Nat.le_trans (bPow _ _) (by decide)
  spare := by decide

theorem pairOfTargets {n r e T V : Nat} {b : Nat → Nat}
    (inner : Inner r e 1 n b)
    (ht : n ≤ T) (ut : T ≤ b 0 + n)
    (hv : n ≤ V) (uv : V ≤ b 1 + n) :
    ∃ G : Graph, G.size = r ∧ c G.rel G.w 2 = e ∧
      c G.rel G.w 3 = T ∧ c G.rel G.w 4 = V := by
  let D := fun i : Nat => if i=0 then T-n else V-n
  have fit : ∀ i, i ≤ 1 → D i ≤ b i := by
    intro i hi
    have eq : i=0 ∨ i=1 := by omega
    rcases eq with rfl|rfl
    · exact Nat.sub_le_iff_le_add.mpr ut
    · exact Nat.sub_le_iff_le_add.mpr uv
  obtain ⟨G,sz,e,hg⟩ := inner D fit
  exact ⟨G,sz,e,(hg 0 (by decide)).trans (Nat.add_sub_of_le ht),
    (hg 1 (by decide)).trans (Nat.add_sub_of_le hv)⟩

theorem simultaneous (triangles fours : Nat)
    (lt : 2^96 ≤ triangles) (ht : triangles ≤ 2^193)
    (lf : 2^96 ≤ fours) (hf : fours ≤ 2^97) :
    ∃ G : Graph, G.size = 2^95 ∧ c G.rel G.w 2 = 2^187 ∧
      c G.rel G.w 3 = triangles ∧ c G.rel G.w 4 = fours := by
  exact pairOfTargets (inner23 concrete) lt (Nat.le_trans ht (by decide))
    lf (Nat.le_trans hf (by decide))

end GP.Rows.Examples

-- Audit

/- Print every new theorem's dependencies, then the main statements
   including their hypotheses. -/
#print axioms GP.Rows.pascal
#print axioms GP.Rows.mono
#print axioms GP.Rows.small
#print axioms GP.Rows.diag
#print axioms GP.Rows.convex
#print axioms GP.Rows.triangular
#print axioms GP.Rows.cons
#print axioms GP.Rows.twice
#print axioms GP.Rows.perm
#print axioms GP.Rows.cap
#print axioms GP.Rows.edgeCons
#print axioms GP.Rows.full
#print axioms GP.Rows.degHead
#print axioms GP.Rows.inc
#print axioms GP.Rows.hand
#print axioms GP.Rows.totalLower
#print axioms GP.Rows.least
#print axioms GP.Rows.removeMin
#print axioms GP.Rows.orderMin
#print axioms GP.Rows.pas2
#print axioms GP.Rows.tri
#print axioms GP.Rows.minBound
#print axioms GP.Rows.strictMin
#print axioms GP.Rows.noEdges
#print axioms GP.Rows.bStep
#print axioms GP.Rows.eStep
#print axioms GP.Rows.colex
#print axioms GP.Rows.triGap
#print axioms GP.Rows.jump
#print axioms GP.Rows.gap
#print axioms GP.Rows.cut
#print axioms GP.Rows.addNext
#print axioms GP.Rows.complete
#print axioms GP.Rows.witnessCount
#print axioms GP.Rows.realize
#print axioms GP.Rows.proposition13
#print axioms GP.Rows.sumMono
#print axioms GP.Rows.sumSpan
#print axioms GP.Rows.sumLe
#print axioms GP.Rows.sumConst
#print axioms GP.Rows.yes
#print axioms GP.Rows.no
#print axioms GP.Rows.rowCap
#print axioms GP.Rows.rowHoles
#print axioms GP.Rows.block
#print axioms GP.Rows.blocks
#print axioms GP.Rows.finite25
#print axioms GP.Rows.twiceBlocks
#print axioms GP.Rows.point
#print axioms GP.Rows.falling
#print axioms GP.Rows.quantitative19
#print axioms GP.Rows.crossing
#print axioms GP.Rows.path
#print axioms GP.Rows.digits
#print axioms GP.Rows.Pick.edgeBound
#print axioms GP.Rows.Ratios.valid
#print axioms GP.Rows.nonlinear
#print axioms GP.Rows.box
#print axioms GP.Rows.meet
#print axioms GP.Rows.lowerJoin
#print axioms GP.Rows.same
#print axioms GP.Rows.outside
#print axioms GP.Rows.Helpers.combine
#print axioms GP.Rows.Helpers.build
#print axioms GP.Rows.Helpers.row
#print axioms GP.Rows.linearCount
#print axioms GP.Rows.independentZero
#print axioms GP.Rows.Bank.read
#print axioms GP.Rows.balance
#print axioms GP.Rows.fixedEdges
#print axioms GP.Rows.rightMono
#print axioms GP.Rows.separate
#print axioms GP.Rows.mixed
#print axioms GP.Rows.Groups.many
#print axioms GP.Rows.move
#print axioms GP.Rows.rotate
#print axioms GP.Rows.transfer
#print axioms GP.Rows.isolated
#print axioms GP.Rows.coreInterval
#print axioms GP.Rows.CoreAt.covers
#print axioms GP.Rows.exchange11
#print axioms GP.Rows.shiftExt
#print axioms GP.Rows.elemNext
#print axioms GP.Rows.elemStep
#print axioms GP.Rows.elemRatio
#print axioms GP.Rows.convStep
#print axioms GP.Rows.convShift
#print axioms GP.Rows.convBase
#print axioms GP.Rows.convExt
#print axioms GP.Rows.convAdd
#print axioms GP.Rows.convEq
#print axioms GP.Rows.addPart
#print axioms GP.Rows.addOuter
#print axioms GP.Rows.join21
#print axioms GP.Rows.gridWidth
#print axioms GP.Rows.gridSpan
#print axioms GP.Rows.gridFit
#print axioms GP.Rows.decode
#print axioms GP.Rows.boxInterval
#print axioms GP.Rows.merge12
#print axioms GP.Rows.relabel
#print axioms GP.Rows.disjoint
#print axioms GP.Rows.union
#print axioms GP.Rows.unionSize
#print axioms GP.Rows.piece
#print axioms GP.Rows.copies
#print axioms GP.Rows.powers
#print axioms GP.Rows.noLeft
#print axioms GP.Rows.rectangleCount
#print axioms GP.Rows.filler
#print axioms GP.Rows.descend
#print axioms GP.Rows.inner23
#print axioms GP.Rows.sumAdd
#print axioms GP.Rows.sumEq
#print axioms GP.Rows.partition
#print axioms GP.Rows.exactCount
#print axioms GP.Rows.windowBound
#print axioms GP.Rows.offset14
#print axioms GP.Rows.Certified.window
#print axioms GP.Rows.upper19
#print axioms GP.Rows.second18
#print axioms GP.Rows.derivative
#print axioms GP.Rows.Adds.effect
#print axioms GP.Rows.swapBound
#print axioms GP.Rows.graphExchange
#print axioms GP.Rows.sumSingle
#print axioms GP.Rows.strict12
#print axioms GP.Rows.harmonic
#print axioms GP.Rows.unionBound
#print axioms GP.Rows.discarded
#print axioms GP.Rows.scales12
#print axioms GP.Rows.Examples.av
#print axioms GP.Rows.Examples.ind
#print axioms GP.Rows.Examples.cross
#print axioms GP.Rows.Examples.d1
#print axioms GP.Rows.Examples.d3
#print axioms GP.Rows.Examples.comp
#print axioms GP.Rows.Examples.allowed
#print axioms GP.Rows.Examples.data
#print axioms GP.Rows.Examples.triangleInterval
#print axioms GP.Rows.Examples.bPow
#print axioms GP.Rows.Examples.concrete
#print axioms GP.Rows.Examples.pairOfTargets
#print axioms GP.Rows.Examples.simultaneous

#check @GP.Rows.colex
#check @GP.Rows.proposition13
#check @GP.Rows.finite25
#check @GP.Rows.quantitative19
#check @GP.Rows.strict12
#check @GP.Rows.crossing
#check @GP.Rows.balance
#check @GP.Rows.coreInterval
#check @GP.Rows.graphExchange
#check @GP.Rows.join21
#check @GP.Rows.inner23
#check @GP.Rows.merge12
#check @GP.Rows.offset14
#check @GP.Rows.exactCount
#check @GP.Rows.upper19
#check @GP.Rows.scales12
#check @GP.Rows.second18
#check @GP.Rows.Examples.triangleInterval
#check @GP.Rows.Examples.simultaneous
