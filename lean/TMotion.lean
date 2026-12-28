import TTower
namespace GP.Digits.Tall
open GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


namespace Tower
variable {n k W : Nat} {D : Tower n k W} {R S T : Relation} {x y : Nat}
theorem keepCut (ok : D.Accept R) (tar : D.Accept T) (off : T.edge x y=false)
    (step : Change R S x y) : D.Accept S := by
  have a := allowedCut (u:=D.fix) (v:=D.q) (R:=R) (T:=T)
    ⟨ok.1,fun i hi => ok.2.1 i (List.take_subset _ _ hi)⟩
    ⟨tar.1,fun i hi => tar.2.1 i (List.take_subset _ _ hi)⟩ off step
  have join (u v : Word) (j : Joined R u v) (z : Joined T u v) : Joined S u v := by
    intro i hi l hl
    have h := z i hi l hl
    have no : ¬pair x y i l := by
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rw [off] at h; contradiction
      · rw [T.sym,off] at h; contradiction
    exact (step.rest i l no).symm.trans (j i hi l hl)
  refine ⟨a.1,join _ _ ok.2.1 tar.2.1,ok.2.2.cut tar.2.2 ?_⟩
  intro i j h g
  have no : ¬pair x y i j := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [off] at g;contradiction
    · rw [T.sym,off] at g;contradiction
  exact (step.rest i j no).symm.trans h

theorem keepPut (ok : D.Accept S) (tar : D.Accept T) (on : T.edge x y=true)
    (step : Change R S x y) : D.Accept R := by
  have a := allowedPut (u:=D.fix) (v:=[]) (T:=T) ⟨ok.1,by simp [Joined]⟩
    ⟨tar.1,by simp [Joined]⟩ on step
  exact ⟨a.1,fun _ hi _ hj => step.le _ _ (ok.2.1 _ hi _ hj),
    ok.2.2.lift (fun _ _ _ _ => step.le _ _)⟩

theorem effect (D : Tower n k W) (ch : Change R S x y) :
    D.base S ≤ D.base R ∧ D.base R ≤ D.base S+aux k*n^k := by
  have hn := D.mass
  have main := changedSub ch D.nd (show D.w.length≤n by omega) k
  have h {v : Word} (s : v.Sublist D.w) :
      c S v (k+1) ≤ c R v (k+1) ∧ c R v (k+1) ≤ c S v (k+1)+n^k := by
    have t := changedSub ch (D.nd.sublist s)
      (Nat.le_trans s.length_le (show D.w.length≤n by omega)) (k-1)
    have kp : 0<k := D.size.ord
    rw [show k-1+2=k+1 by omega] at t
    have := Nat.pow_le_pow_right (show 0<n by unfold aux at hn;omega) (show k-1≤k by omega)
    omega
  have q := h D.subQ
  have u := h D.subU

  have agg (j : Nat) :
      sum (D.portion S) j ≤ sum (D.portion R) j ∧
        sum (D.portion R) j ≤ sum (D.portion S) j+j*n^k := by
    induction j with
    | zero => simp [sum]
    | succ j ih =>
      have t := h ((D.subPre (W^j)).trans D.subQ)
      rw [sum,sum,Nat.succ_mul]
      unfold portion at ih ⊢
      omega
  have a := agg (depth k)
  unfold base baseline startGain aux
  rw [Nat.add_mul,show 3*n^k=n^k+n^k+n^k by omega]
  omega

theorem equalBase (eq : Agrees R T D.w) : D.base R=D.base T := by
  have aux {v : Word} (s : v.Sublist D.w) : c R v (k+1)=c T v (k+1) :=
    same (fun i hi j hj => eq i (s.subset hi) j (s.subset hj)) _
  have agg (j : Nat) : sum (D.portion R) j=sum (D.portion T) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [sum,sum,ih,portion,portion,aux ((D.subPre _).trans D.subQ)]
  unfold base baseline startGain
  rw [same eq,aux D.subQ,aux D.subU,agg]

theorem toward (ok : D.Accept R) (tar : D.Accept T)
    (size : c R D.w 2=c T D.w 2) (lt : c (common R T) D.w 2 < c R D.w 2) :
    ∃ S : Relation, D.Accept S ∧ c S D.w 2=c T D.w 2 ∧
        c (common S T) D.w 2=c (common R T) D.w 2+1 ∧
        D.base S ≤ D.base R+aux k*n^k := by
  obtain ⟨x,hx,y,hy,hxy,miss⟩ := witnessEdge R _ D.w lt
  have off : T.edge x y=false := by simpa [common,hxy] using miss
  let F := setEdge R x y false
  have step : Change R F x y := cutEdge hxy
  have keep : c (common R T) D.w 2=c (common F T) D.w 2 := same (step.keep off) _
  have loss := step.effect D.nd hx hy
  have okF := keepCut ok tar off step
  obtain ⟨a,ha,b,hb,hab,miss'⟩ := witnessEdge T (common F T) D.w (by omega)
  have diff : a≠b := by intro eq;rw [eq,T.irr] at hab;contradiction
  have hF : F.edge a b=false := by simpa [common,hab] using miss'
  have new := putEdge diff hF
  have cnt := new.effect D.nd ha hb
  have gain := (new.gain hab).effect D.nd ha hb
  have dec := D.effect step
  have inc := D.effect new
  exact ⟨_,keepPut okF tar hab new,by omega,by omega,by omega⟩


theorem pathOf {E : Nat} (ok : D.Accept R) (tar : D.Accept T)
    (count : c R D.w 2 + D.pay=E) (target : c T D.w 2+D.pay=E)
    (span : aux k*n^k ≤ (tall k W)^(k+1)) :
    ∃ (t : Nat) (f : Nat → Nat), f 0=D.base R ∧ f t=D.base T ∧
       (∀ i, i ≤ t → CoreAt n E k (aux k*n^k) (f i)) ∧
       ∀ i, i < t → f (i+1) ≤ f i+aux k*n^k+1 := by
  generalize he : c T D.w 2-c (common R T) D.w 2 = b
  induction b generalizing R with
  | zero =>
    have l := commonLeft R T D.w
    have eq := equalBase (D:=D) (R:=R) (T:=T) (allSame D.nd (by omega) (by omega))
    exact ⟨0,fun _ => D.base R,rfl,eq,fun _ _ => D.core R ok count span,
      fun i hi => by omega⟩
  | succ b ih =>
    obtain ⟨S,good,cnt,gain,step⟩ := toward ok tar (by omega) (by omega)
    obtain ⟨t,f,first,last,cores,adj⟩ := ih good (by omega) (by omega)
    let g : Nat → Nat := fun j => match j with | 0 => D.base R | a+1 => f a
    refine ⟨t+1,g,rfl,last,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact D.core R ok count span
      | succ i => exact cores i (by omega)
    · intro i hi
      cases i with
      | zero =>
        change f 0 ≤ D.base R + aux k*n^k+1
        omega
      | succ i => exact adj i (by omega)

theorem ndq (D : Tower n k W) : (D.u++D.q).Nodup := D.nd.sublist D.sub

theorem clear (cross : D.Cross R) :
    ∃ S, D.Accept S ∧ c S D.w 2+c R D.fix 2=c R D.w 2 ∧
       D.base S ≤ D.base R ∧ D.base R ≤ D.base S+c R D.fix 2*(aux k*n^k) := by
  have sub : D.fix.Sublist D.w := (List.take_sublist (depth k*chips k W) D.u).trans D.subU
  have dis (i : Nat) (hi : i∈D.fix) : i∉D.q := by
    intro h
    have := cross.1 i (List.take_subset _ _ hi) i h
    rw [R.irr] at this;contradiction
  generalize he : c R D.fix 2 = b
  induction b generalizing R with
  | zero => exact ⟨R,⟨independentOfZero R _ he,cross⟩,by omega,by omega,by omega⟩
  | succ b ih =>
    have ze : c blank D.fix 2=0 := independentZero (R:=blank) (u:=D.fix) (fun _ _ _ _ => rfl) (by decide)
    obtain ⟨x,hx,y,hy,yes,_⟩ := witnessEdge R blank D.fix (by omega)
    have step := cutEdge yes
    have move := step.effect D.nd (sub.subset hx) (sub.subset hy)
    have drop := step.effect (D.nd.sublist sub) hx hy
    have down := D.effect step
    have keep (i j : Nat) (hj : j∈D.q) : R.edge i j=(setEdge R x y false).edge i j := by
      have nx : j≠x := fun eq => dis x hx (eq ▸ hj)
      have ny : j≠y := fun eq => dis y hy (eq ▸ hj)
      exact step.rest i j (by unfold pair;omega)
    have next : D.Cross (setEdge R x y false) :=
      ⟨fun i hi j hj => (keep i j hj).symm.trans (cross.1 i hi j hj),
        cross.2.lift (fun i _ j hj eq => (keep i j hj).symm.trans eq)⟩
    obtain ⟨S,ok,edges,d,up⟩ := ih next (by omega)
    rw [Nat.succ_mul]
    exact ⟨S,ok,by omega,by omega,by omega⟩

theorem reduce (ok : D.Accept R) (tar : D.Accept T)
    (b : Nat) (le : c T D.w 2+b ≤ c R D.w 2) :
    ∃ S, D.Accept S ∧ c S D.w 2+b=c R D.w 2 ∧ D.base S ≤ D.base R ∧
        D.base R ≤ D.base S+b*(aux k*n^k) := by
  induction b generalizing R with
  | zero => exact ⟨R,ok,by omega,by omega,by omega⟩
  | succ b ih =>
    obtain ⟨x,hx,y,hy,on,off⟩ := witnessEdge R T D.w (by omega)
    have step := cutEdge on
    have good := keepCut ok tar off step
    have loss := step.effect D.nd hx hy
    have t := D.effect step
    obtain ⟨S,g,ed,d,h⟩ := ih good (by omega)
    rw [Nat.succ_mul]
    exact ⟨S,g,by omega,by omega,by omega⟩

theorem increase (ok : D.Accept R) (tar : D.Accept T)
    (b : Nat) (le : c R D.w 2+b ≤ c T D.w 2) :
    ∃ S, D.Accept S ∧ c S D.w 2=c R D.w 2+b ∧ D.base R ≤ D.base S ∧
       D.base S ≤ D.base R+b*(aux k*n^k) := by
  induction b generalizing R with
  | zero => exact ⟨R,ok,by omega,by omega,by omega⟩
  | succ b ih =>
    obtain ⟨x,hx,y,hy,on,off⟩ := witnessEdge T R D.w (by omega)
    have step := putEdge (show x ≠ y by intro eq;rw [eq,T.irr] at on;contradiction) off
    have good := keepPut ok tar on step
    have gain := step.effect D.nd hx hy
    have t := D.effect step
    obtain ⟨S,g,ed,d,h⟩ := ih good (by omega)
    rw [Nat.succ_mul]
    exact ⟨S,g,by omega,by omega,by omega⟩

structure Feasible (D : Tower n k W) (E : Nat) : Prop where
  low : ∃ T, D.Accept T ∧ c T D.w 2+D.pay≤E
  high : ∃ T, D.Accept T ∧ E≤c T D.w 2+D.pay

theorem tune {E : Nat} (space : D.Feasible E) (cross : D.Cross R) :
    ∃ S, D.Accept S ∧ c S D.w 2+D.pay=E ∧
       D.base S ≤ D.base R+(E+c R D.fix 2-(c R D.w 2+D.pay))*(aux k*n^k) ∧
       D.base R ≤ D.base S+(c R D.fix 2+(c R D.w 2+D.pay-E))*(aux k*n^k) := by
  obtain ⟨A,ok,ed,d,u⟩ := clear cross
  by_cases need : c A D.w 2+D.pay≤E
  · obtain ⟨T,tar,h⟩ := space.high
    obtain ⟨S,g,e,l,s⟩ := increase ok tar (E-(c A D.w 2+D.pay)) (by omega)
    rw [show E+c R D.fix 2-(c R D.w 2+D.pay)=E-(c A D.w 2+D.pay) by omega,Nat.add_mul]
    exact ⟨S,g,by omega,by omega,by omega⟩
  · obtain ⟨T,tar,h⟩ := space.low
    obtain ⟨S,g,e,l,s⟩ := reduce ok tar (c A D.w 2+D.pay-E) (by omega)
    have := Nat.mul_le_mul_right (aux k*n^k) (show c A D.w 2+D.pay-E≤c R D.w 2+D.pay-E by omega)
    rw [Nat.add_mul]
    exact ⟨S,g,by omega,by omega,by omega⟩

end Tower
end GP.Digits.Tall
