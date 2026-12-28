import Schedule
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem changedSub {R S : Relation} {x y n : Nat} {v : Word}
    (cut : Change R S x y) (nd : v.Nodup) (size : v.length ≤ n) (k : Nat) :
    c S v (k+2) ≤ c R v (k+2) ∧ c R v (k+2) ≤ c S v (k+2)+n^k := by
  by_cases both : x∈v ∧ y∈v
  · have eq := (onePair cut nd both.1 both.2).effect k
    have le := Nat.le_trans (mono (Nat.le_trans (Nat.sub_le v.length 2) size) k) (Examples.bPow _ k)
    exact ⟨eq.1,Nat.le_trans eq.2 (Nat.add_le_add_left le _)⟩
  have ag : Agrees R S v := by
    intro i hi j hj
    apply cut.rest
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact both ⟨hi,hj⟩
    · exact both ⟨hj,hi⟩
  rw [same ag];omega

namespace Layout
variable {n k W : Nat} {D : Layout n k W} {R S T : Relation} {x y : Nat}

def Cross (D : Layout n k W) (R : Relation) :=
  Joined R D.u D.q ∧ Joined R D.v D.z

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
  exact ⟨a.1,join _ _ ok.2.1 tar.2.1,join _ _ ok.2.2 tar.2.2⟩

theorem keepPut (ok : D.Accept S) (tar : D.Accept T) (on : T.edge x y=true)
    (step : Change R S x y) : D.Accept R := by
  have a := allowedPut (u:=D.fix) (v:=[]) (T:=T) ⟨ok.1,by simp [Joined]⟩
    ⟨tar.1,by simp [Joined]⟩ on step
  exact ⟨a.1,fun _ hi _ hj => step.le _ _ (ok.2.1 _ hi _ hj),
    fun _ hi _ hj => step.le _ _ (ok.2.2 _ hi _ hj)⟩

theorem effect (D : Layout n k W) (ch : Change R S x y) :
    D.base S ≤ D.base R ∧ D.base R ≤ D.base S+7*n^k := by
  have hn := D.mass
  have main := changedSub ch D.nd (show D.w.length≤n by omega) k
  have h {v : Word} (s : v.Sublist D.w) :
      c S v (k+1) ≤ c R v (k+1) ∧ c R v (k+1) ≤ c S v (k+1)+n^k := by
    have t := changedSub ch (D.nd.sublist s)
      (Nat.le_trans s.length_le (show D.w.length≤n by omega)) (k-1)
    have kp : 0<k := by rcases D.order with g|g <;> omega
    rw [show k-1+2=k+1 by omega] at t
    have := Nat.pow_le_pow_right (show 0<n by omega) (show k-1≤k by omega)
    omega
  have q := h D.subQ
  have u := h D.subU
  have a := h ((D.subPre (W^0)).trans D.subQ)
  have b := h ((D.subPre (W^1)).trans D.subQ)
  have c := h ((D.subPre (W^2)).trans D.subQ)
  have d := h ((D.subPre (W^3)).trans D.subQ)
  unfold base baseline startGain portion
  omega

theorem equalBase (eq : Agrees R T D.w) : D.base R=D.base T := by
  have aux {v : Word} (s : v.Sublist D.w) : c R v (k+1)=c T v (k+1) :=
    same (fun i hi j hj => eq i (s.subset hi) j (s.subset hj)) _
  unfold base baseline startGain portion
  rw [same eq,aux D.subQ,aux D.subU,aux ((D.subPre _).trans D.subQ),
      aux ((D.subPre _).trans D.subQ),aux ((D.subPre _).trans D.subQ),aux ((D.subPre _).trans D.subQ)]

theorem toward (ok : D.Accept R) (tar : D.Accept T)
    (size : c R D.w 2=c T D.w 2) (lt : c (common R T) D.w 2 < c R D.w 2) :
    ∃ S : Relation, D.Accept S ∧ c S D.w 2=c T D.w 2 ∧
        c (common S T) D.w 2=c (common R T) D.w 2+1 ∧
        D.base S ≤ D.base R+7*n^k := by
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
    (span : 7*n^k ≤ (side W)^(k+1)) :
    ∃ (t : Nat) (f : Nat → Nat), f 0=D.base R ∧ f t=D.base T ∧
       (∀ i, i ≤ t → CoreAt n E k (7*n^k) (f i)) ∧
       ∀ i, i < t → f (i+1) ≤ f i+7*n^k+1 := by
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
        change f 0 ≤ D.base R + 7*n^k+1
        omega
      | succ i => exact adj i (by omega)

end Layout
end GP.Digits.Next
