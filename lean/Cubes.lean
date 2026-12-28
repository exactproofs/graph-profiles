import Rounding
namespace GP.Digits
open GP.Rows
set_option maxHeartbeats 2000000


abbrev cubes (u : Word) := total (fun x => x*x*x) u

/-- Newton's identity in nonnegative integer form. -/
theorem newton (u : Word) :
    3*elem u 3 + total id u*total id u*total id u =
    3*(total id u*elem u 2)+cubes u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    let N := total id u
    rw [elemStep,elemStep a u 1,first]
    change 3*(elem u 3+a*elem u 2)+(N+a)*(N+a)*(N+a) =
      3*((N+a)*(elem u 2+a*N))+(cubes u+a*a*a)
    change 3*elem u 3+N*N*N=3*(N*elem u 2)+cubes u at ih
    rw [squared]
    simp only [Nat.add_mul,Nat.mul_add]
    rw [show N*N*a = N*(a*N) by ac_rfl,
        show a*a*N=a*(a*N) by ac_rfl,
        show 2*(N*a)*N=2*(N*(a*N)) by ac_rfl,
        show 2*(N*a)*a=2*(a*(a*N)) by ac_rfl]
    omega

theorem sqShift (a b k : Nat) (ab : a ≤ b+k) (ba : b ≤ a+k) :
    a*a+b*b ≤ 2*(a*b)+k*k := by
  have one (x y : Nat) (h : x≤y) (l : y≤x+k) :
      x*x+y*y ≤ 2*(x*y)+k*k := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    have zz := Nat.mul_le_mul (show z ≤ k by omega) (show z ≤ k by omega)
    rw [squared,Nat.mul_add x x z];omega
  rcases Nat.le_total a b with h|h
  · exact one a b h ba
  · rw [Nat.add_comm (a*a),Nat.mul_comm a b];exact one b a h ab

theorem cubeShift (a b k r s : Nat) (eq : b+s=a+r) (hr : r<k) (hs : s<k) :
    b*b*b + 3*(a*a*s) ≤ a*a*a+3*(a*a*r)+(b+2*a)*(k*k) := by
  have h := Nat.mul_le_mul_left (b+2*a) (sqShift a b k (by omega) (by omega))
  rw [Nat.mul_add _ _ (k*k),Nat.mul_add _ (a*a),Nat.add_mul _ _ (a*a),
      Nat.add_mul _ _ (b*b),Nat.add_mul _ _ (2*(a*b))] at h
  rw [show b*(a*a)=a*a*b by ac_rfl,show 2*a*(a*a)=2*(a*a*a) by ac_rfl,
      show b*(b*b)=b*b*b by ac_rfl,show 2*a*(b*b)=2*(a*b*b) by ac_rfl,
      show b*(2*(a*b))=2*(a*b*b) by ac_rfl,
      show 2*a*(2*(a*b))=2*2*(a*a*b) by ac_rfl] at h
  have g := congrArg (fun z => a*a*z) eq
  dsimp only at g
  rw [Nat.mul_add,Nat.mul_add] at g
  omega

theorem squareLoss (a b k : Nat) (ab : a ≤ b+k) :
    a*a ≤ b*b+2*k*a := by
  have h := Nat.mul_le_mul_left a ab
  rw [Nat.mul_add] at h
  have := squareAM a b
  rw [show 2*k*a=2*(a*k) by ac_rfl]
  omega

def Rounded (k : Nat) : Nat → Word → Word → Nat → Prop
 | r, [], [], s => s=r
 | r, a::u, b::v, s => ∃ t, t<k ∧ k*b+t=a+r ∧ Rounded k t u v s
 | _, _, _, _ => False

theorem roundMake (k r : Nat) (hk : 0<k) (hr : r<k) (u : Word) :
    ∃ v s, s<k ∧ Rounded k r u v s := by
  induction u generalizing r with
  | nil => exact ⟨[],r,hr,rfl⟩
  | cons a u ih =>
    have ht := Nat.mod_lt (a+r) hk
    obtain ⟨v,s,hs,h⟩ := ih _ ht
    exact ⟨(a+r)/k::v,s,hs,(a+r)%k,ht,Nat.div_add_mod _ _,h⟩

theorem roundSum {k r s : Nat} {u v : Word} (h : Rounded k r u v s) :
    k*total id v+s=total id u+r := by
  induction u generalizing r v with
  | nil =>
    cases v with
    | nil => simp only [Rounded] at h;simp [total,h]
    | cons => exact False.elim h
  | cons a u ih =>
    cases v with
    | nil => exact False.elim h
    | cons b v =>
      obtain ⟨t,_,e,h⟩ := h
      have := ih h
      change k*(total id v+b)+s=total id u+a+r
      rw [Nat.mul_add];omega

theorem roundSq {k r s : Nat} {u v : Word} (h : Rounded k r u v s) (hr : r<k) :
    sq u ≤ k*k*sq v+2*k*total id u := by
  induction u generalizing r v with
  | nil =>
    cases v with
    | nil => simp [sq,total]
    | cons => exact False.elim h
  | cons a u ih =>
    cases v with
    | nil => exact False.elim h
    | cons b v =>
      obtain ⟨t,ht,e,h⟩ := h
      have prev := ih h ht
      have step := squareLoss a (k*b) k (by omega)
      rw [show k*b*(k*b)=k*k*(b*b) by ac_rfl] at step
      change sq u+a*a ≤ k*k*(sq v+b*b)+2*k*(total id u+a)
      rw [Nat.mul_add,Nat.mul_add (2*k)]
      omega


abbrev Sorted (u : Word) := u.Pairwise (fun a b => b ≤ a)

theorem roundCube {k r s : Nat} {u v : Word} (h : Rounded k r u v s)
    (hr : r<k) (sort : Sorted u) (M : Nat) (bound : ∀ a∈u, a≤M) :
    k*k*k*cubes v ≤ cubes u+3*(M*M*r)+(k*total id v+2*total id u)*(k*k) := by
  induction u generalizing M r v with
  | nil =>
    cases v with
    | nil => simp [cubes,total]
    | cons => exact False.elim h
  | cons a u ih =>
    cases v with
    | nil => exact False.elim h
    | cons b v =>
      obtain ⟨t,ht,e,h⟩ := h
      obtain ⟨desc,ordered⟩ := List.pairwise_cons.mp sort
      have prev := ih h ht ordered a desc
      have le := bound a (by simp)
      have cmp := Nat.mul_le_mul_right r (Nat.mul_le_mul le le)
      have step := cubeShift a (k*b) k r t e hr ht
      rw [show k*b*(k*b)*(k*b)=k*k*k*(b*b*b) by ac_rfl] at step
      change k*k*k*(cubes v+b*b*b) ≤ (cubes u+a*a*a)+3*(M*M*r)+
          (k*(total id v+b)+2*(total id u+a))*(k*k)
      rw [Nat.mul_add,Nat.mul_add k (total id v),Nat.mul_add 2,
        show k*total id v+k*b+(2*total id u+2*a) =
          k*total id v+2*total id u+(k*b+2*a) by omega,Nat.add_mul]
      omega

theorem roundMax {k r s A : Nat} {u v : Word} (h : Rounded k r u v s) (hr : r<k)
    (bound : ∀ a∈u, a≤k*A) : ∀ b∈v, b≤A := by
  induction u generalizing r v with
  | nil =>
    cases v with
    | nil => simp
    | cons => exact False.elim h
  | cons a u ih =>
    cases v with
    | nil => exact False.elim h
    | cons b v =>
      obtain ⟨t,ht,e,h⟩ := h
      intro x hx
      rcases List.mem_cons.mp hx with eq|m
      · subst x
        have := bound a (by simp)
        by_cases le : b≤A
        · exact le
        · have hh := Nat.mul_le_mul_left k (show A+1 ≤ b by omega)
          rw [Nat.mul_succ] at hh
          omega
      exact ih h ht (fun i hi => bound i (by simp [hi])) x m

theorem roundExact (k n : Nat) (hk : 0<k) (u : Word) (sz : total id u=k*n) :
    ∃ v, total id v=n ∧ Rounded k 0 u v 0 := by
  obtain ⟨v,s,hs,h⟩ := roundMake k 0 hk hk u
  have eq := roundSum h
  rw [sz,Nat.add_zero] at eq
  have hn : n ≤ total id v := by
    apply Classical.byContradiction
    intro no
    have := Nat.mul_le_mul_left k (show total id v+1 ≤ n by omega)
    rw [Nat.mul_succ] at this
    omega
  have hv := Nat.mul_le_mul_left k hn
  have s0 : s=0 := by omega
  subst s
  exact ⟨v,Nat.le_antisymm ((Nat.le_of_mul_le_mul_left (by omega : k*total id v ≤ k*n) hk)) hn,h⟩

end GP.Digits
