import Stages
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem flatCost {n E : Nat} {u : Word} (sz : total id u=n)
    (len : 0<u.length) (flat : Flat u)
    (right : u.length*(2*E)+n*n ≤ u.length*(n*n)) :
    2*E ≤ 2*elem u 2+u.length := by
  obtain ⟨a,near⟩ := flat
  have v := nearTangent a u (fun x hx => by obtain ⟨l,r⟩ := near x hx;omega)
  rw [sz] at v
  have h := Nat.mul_le_mul_left u.length v
  rw [Nat.mul_add,Nat.mul_add,show u.length*(u.length*(a*a))=u.length*a*(u.length*a) by ac_rfl,
    show u.length*(2*(a*n))=2*((u.length*a)*n) by ac_rfl] at h
  have b := squareAM (u.length*a) n
  have t := squares u
  rw [sz] at t
  have s := congrArg (fun z => u.length*z) t
  dsimp only at s
  rw [Nat.mul_add] at s
  apply cancelPos len
  rw [Nat.mul_add]
  omega

theorem pointExists (n i E : Nat)
    (left : i*(n*n) ≤ (i+1)*(2*E)) (right : (i+2)*(2*E) ≤ (i+1)*(n*n)) :
    ∃ a b u M r, Point n i M a b u r ∧ M≤E ∧ E≤M+(i+1) ∧ (M=E ∨ r=0) := by
  obtain ⟨a,u,s⟩ := initialStage n i
  have le : level a 0 u ≤ E := by
    have eq : level a 0 u=elem (a::u) 2 := by
      rw [partCount,elemStep,show 1+1=2 by rfl,Nat.add_zero,Nat.mul_zero,Nat.add_zero,
        Nat.mul_comm a]
    rw [eq]
    have h := cauchy (a::u)
    have t := squares (a::u)
    have size : total id (a::u)=n := by
      change total id u+a=n
      have := s.sz
      omega
    rw [size,List.length_cons,s.len] at h
    rw [size] at t
    have cmp := congrArg (fun z => (i+1)*z) t
    dsimp only at cmp
    rw [Nat.mul_add,Nat.succ_mul i (n*n)] at cmp
    apply cancelPos (show 0<(i+1)*2 by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  obtain ⟨x,y,v,M,r,p,l,alt⟩ := reachLevel n s le (by omega)
  refine ⟨x,y,v,M,r,p,l,?_,?_⟩
  · rcases alt with same|⟨flat,rfl⟩
    · omega
    have e : elem (x::y::v) 2 = M := p.edges
    have len : (x::y::v).length=i+2 := by simp [p.stage.len]
    have z := flatCost (E:=E) p.stage.mass (by omega) flat (by
      rw [len,Nat.succ_mul (i+1) (n*n)]
      omega)
    rw [len,e] at z
    omega
  · exact alt.imp_right And.right

end GP.Digits.Next
