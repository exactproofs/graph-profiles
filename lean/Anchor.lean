import Envelope
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem matched (d : Int) (u : Word) (flat : ∀ a∈u, d≤a ∧ (a:Int)≤d+1) :
    ∃ c : Int, 0≤c ∧ (d+1)*c≤(total id u : Int) ∧
    energy (total id u) (elem u 2) (elem u 3) d = (d+1)*c ∧
    mass (total id u) (elem u 2) d u.length=c := by
  induction u with
  | nil =>
    refine ⟨0,by decide,by simp [total],?_⟩
    change energy 0 0 0 d=(d+1)*0 ∧ mass 0 0 d 0=0
    simp [energy,mass]
  | cons a u ih =>
    obtain ⟨c,hc,le,cost,eq⟩ := ih (fun x hx => flat x (by simp [hx]))
    have ha := flat a (by simp)
    have r := block (total id u) (elem u 2) (elem u 3) d a u.length 1
    rw [total,elemStep a u 1,elemStep a u 2,GP.Digits.first,show 1+1=2 by rfl,show 2+1=3 by rfl]
    simp only [id_eq,List.length_cons,Int.ofNat_add,Int.ofNat_mul,show ((1:Nat):Int)=1 by rfl,
      r.1,r.2,cost,eq]
    rcases (show (a:Int)=d ∨ (a:Int)=d+1 by omega) with z|z
    · refine ⟨c,hc,by omega,?_⟩
      rw [z]; constructor <;> ipoly
    · refine ⟨c+1,by omega,?_,?_⟩
      · rw [Int.mul_add,Int.mul_one];omega
      rw [z];constructor <;> ipoly

theorem pointCost {n i E a b r : Nat} {u : Word} (p : Point n i E a b u r) :
    ∃ z : Int, 0≤z ∧ ((a:Int)+1)*z ≤ (total id u : Int) ∧
    mass n E a ((i:Int)+2) = ((a:Int)-b)*(a-b)+z+2*r ∧
    energy n E (elem (a::b::u) 3) a =
      (b:Int)*(a-b)*(a-b)+((a:Int)+1)*z+(3*(n:Int)-4*a)*r := by
  obtain ⟨z,hz,sz,cost,eq⟩ := matched a u (fun x hx => by have := p.stage.bal x hx;omega)
  have plus (x : Nat) (v : Word) :
      energy (total id (x::v)) (elem (x::v) 2) (elem (x::v) 3) a =
        energy (total id v) (elem v 2) (elem v 3) a + (x:Int)*(a-x)*(a-x) ∧
      mass (total id (x::v)) (elem (x::v) 2) a (x::v).length =
        mass (total id v) (elem v 2) a v.length + ((a:Int)-x)*(a-x) := by
    have h := block (total id v) (elem v 2) (elem v 3) a x v.length 1
    rw [total,elemStep x v 1,elemStep x v 2,GP.Digits.first,show 1+1=2 by rfl,show 2+1=3 by rfl]
    simp only [id_eq,List.length_cons,Int.ofNat_add,Int.ofNat_mul,show ((1:Nat):Int)=1 by rfl,h.1,h.2]
    generalize (a:Int)=D, (x:Int)=Y
    constructor <;> ipoly
  obtain ⟨left,right⟩ := plus a (b::u)
  have szn : total id (a::b::u)=n := by change total id u+b+a=n;have := p.stage.sz;omega
  have cnt : (((a::b::u).length : Nat):Int)=(i:Int)+2 := by rw [List.length_cons,List.length_cons,p.stage.len];omega
  have pe : elem (a::b::u) 2=E+r := p.edges
  rw [szn,(plus b u).1,cost,pe] at left
  rw [szn,cnt,(plus b u).2,eq,pe] at right
  simp only [Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.ofNat_add] at left right
  refine ⟨z,hz,sz,?_,?_⟩
  · rw [Int.add_comm (((a:Int)-b)*(a-b)) z,←right]
    unfold mass;ipoly
  rw [Int.add_comm ((b:Int)*(a-b)*(a-b)),←left]
  unfold energy
  generalize (n:Int)=N, (a:Int)=D, (r:Int)=R, (E:Int)=F
  ipoly

end GP.Tri
