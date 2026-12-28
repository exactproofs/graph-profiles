import Four
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


variable {R S T : Relation} {w u v : Word} {x y t : Nat}

theorem allowedCut (ok : Allowed R u v) (tar : Allowed T u v) (bad : T.edge x y=false)
    (step : Change R S x y) : Allowed S u v := by
  constructor
  · intro i hi j hj
    cases h : S.edge i j
    · rfl
    · have h' := step.le i j h
      rw [ok.1 _ hi _ hj] at h'; contradiction
  · intro i hi j hj
    have ne : ¬ pair x y i j := by
      intro p
      have tt := tar.2 i hi j hj
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [bad] at tt;contradiction
      · rw [T.sym,bad] at tt;contradiction
    exact (step.rest i j ne).symm.trans (ok.2 i hi j hj)

theorem allowedPut (ok : Allowed S u v) (tar : Allowed T u v) (good : T.edge x y=true)
    (step : Change R S x y) : Allowed R u v := by
  constructor
  · intro i hi j hj
    have ne : ¬ pair x y i j := by
      intro p
      have tt := tar.1 i hi j hj
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [good] at tt;contradiction
      · rw [T.sym,good] at tt;contradiction
    exact (step.rest i j ne).trans (ok.1 i hi j hj)
  · intro i hi j hj
    exact step.le i j (ok.2 i hi j hj)

theorem baseEffect (lab : Labels w u v t) (hx : x∈w) (hy : y∈w)
    (step : Change R S x y) :
    baseline3 S w v ≤ baseline3 R w v ∧ baseline3 R w v ≤ baseline3 S w v+(w.length-2)+1 := by
  have h := step.effect lab.nd hx hy
  have nd := lab.nd.sublist ((List.sublist_append_right u v).trans lab.sub)
  have he := step.onSub nd
  unfold baseline3
  omega

/-- Move a core one exchange toward T, gaining one edge of T. -/
theorem move (lab : Labels w u v t) (ok : Allowed R u v) (tar : Allowed T u v)
    (size : c R w 2 = c T w 2) (lt : c (common R T) w 2 < c R w 2) :
    ∃ S : Relation, Allowed S u v ∧ c S w 2=c T w 2 ∧
        c (common S T) w 2=c (common R T) w 2+1 ∧
        baseline3 S w v ≤ baseline3 R w v+(w.length-2)+1 := by
  obtain ⟨x,hx,y,hy,hxy,miss⟩ := witnessEdge R _ w lt
  have off : T.edge x y=false := by simpa [common,hxy] using miss
  let F := setEdge R x y false
  have step : Change R F x y := cutEdge hxy
  have keep : c (common R T) w 2=c (common F T) w 2 := same (step.keep off) _
  have loss := step.effect lab.nd hx hy
  have okF := allowedCut ok tar off step
  obtain ⟨a,ha,b,hb,hab,miss'⟩ := witnessEdge T (common F T) w (by omega)
  have diff : a≠b := by intro eq;rw [eq,T.irr] at hab;contradiction
  have hF : F.edge a b=false := by simpa [common,hab] using miss'
  have new := putEdge diff hF
  have cnt := new.effect lab.nd ha hb
  have gain := (new.gain hab).effect lab.nd ha hb
  have dec := baseEffect lab hx hy step
  have inc := baseEffect lab ha hb new
  exact ⟨_,allowedPut okF tar hab new,by omega,by omega,by omega⟩

/-- B2. No path, step size or realization hypothesis is needed.
    The cores must have the same number of edges on the same labels. -/
theorem connect (lab : Labels w u v t) (width : w.length+4 ≤ t*t)
    (ok : Allowed R u v) (tar : Allowed T u v) (size : c R w 2 = c T w 2) :
    Covers (Row (w.length+4) (c T w 2+(3*t+1)) 3)
      (baseline3 R w v) (baseline3 T w v+(t*t-1)) := by
  suffices bound : ∀ k : Nat, ∀ S : Relation, Allowed S u v → c S w 2=c T w 2 →
      c T w 2 ≤ c (common S T) w 2+k →
      Covers (Row (w.length+4) (c T w 2+(3*t+1)) 3)
        (baseline3 S w v) (baseline3 T w v+(t*t-1)) from
    bound (c T w 2) R ok size (by omega)
  intro k
  induction k with
  | zero =>
    intro S a b eq
    have le := commonLeft S T w
    have sameOn := allSame lab.nd (show c (common S T) w 2=c S w 2 by omega) b
    have l := same sameOn 3
    have sl := ((List.sublist_append_right u v).trans lab.sub).subset
    have sv : Agrees S T v := fun i hi j hj => sameOn i (sl hi) j (sl hj)
    have e : baseline3 S w v = baseline3 T w v := by unfold baseline3;rw [l,same sv]
    rw [e];exact localFour lab tar
  | succ k ih =>
    intro S a b eq
    by_cases tight : c T w 2 ≤ c (common S T) w 2+k
    · exact ih S a b tight
    obtain ⟨S',a',b',gain,jump⟩ := move lab a tar b (by omega)
    have first := localFour lab a
    rw [b] at first
    exact meet first (ih S' a' b' (by omega)) (by omega)

end GP.Digits
