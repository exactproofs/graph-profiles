import ListModels
namespace GP.Minimum
open GP.Rows GP.Marked
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
def bitsRel (a : List Bool) : GP.Relation where
  edge x y := if x=y then false else
    (a[(max x y)*(max x y-1)/2+min x y]?).getD false
  irr x := by simp
  sym x y := by simp [max_comm x y,min_comm x y,eq_comm]
def forms4 : ℕ → ℕ → ℕ → Matrix
  | 0,0,0 => table (bitsRel [false,false,false,false,false,false]) [0, 1, 2, 3]
  | 1,0,0 => table (bitsRel [false,false,false,false,false,true]) [0, 1, 2, 3]
  | 2,0,0 => table (bitsRel [false,false,false,false,true,true]) [0, 1, 2, 3]
  | 2,0,1 => table (bitsRel [false,false,true,true,false,false]) [0, 1, 2, 3]
  | 3,0,0 => table (bitsRel [false,false,false,true,true,true]) [0, 1, 2, 3]
  | 3,0,1 => table (bitsRel [false,false,true,true,false,true]) [0, 1, 2, 3]
  | 3,1,0 => table (bitsRel [false,false,true,false,true,true]) [0, 1, 2, 3]
  | 4,1,0 => table (bitsRel [false,false,true,true,true,true]) [0, 1, 2, 3]
  | 4,0,0 => table (bitsRel [false,true,true,true,true,false]) [0, 1, 2, 3]
  | 5,2,0 => table (bitsRel [false,true,true,true,true,true]) [0, 1, 2, 3]
  | 6,4,0 => table (bitsRel [true,true,true,true,true,true]) [0, 1, 2, 3]
  | _,_,_ => []
def cert4 (b0 b1 b2 b3 b4 b5 : Bool) : ℕ × Word :=
  (if b0 then (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then (0,[0,1,2,3]) else (0,[2,3,0,1])) else (if b5 then (0,[1,3,0,2]) else (0,[3,1,2,0]))) else (if b4 then (if b5 then (0,[0,3,1,2]) else (0,[3,0,2,1])) else (0,[3,0,1,2]))) else (if b3 then (if b4 then (if b5 then (0,[1,2,0,3]) else (0,[2,1,3,0])) else (0,[1,2,3,0])) else (if b4 then (if b5 then (0,[0,3,1,2]) else (1,[2,3,1,0])) else (if b5 then (1,[1,3,2,0]) else (0,[3,1,2,0]))))) else (if b2 then (if b3 then (if b4 then (if b5 then (0,[0,2,1,3]) else (0,[2,0,3,1])) else (if b5 then (0,[0,2,1,3]) else (1,[2,3,0,1]))) else (if b4 then (0,[0,2,3,1]) else (if b5 then (1,[0,3,2,1]) else (0,[3,0,2,1])))) else (if b3 then (if b4 then (0,[2,0,1,3]) else (if b5 then (1,[1,2,3,0]) else (0,[2,1,3,0]))) else (if b4 then (if b5 then (1,[0,2,3,1]) else (0,[2,0,3,1])) else (if b5 then (1,[0,2,3,1]) else (0,[2,3,0,1])))))) else (if b1 then (if b2 then (if b3 then (if b4 then (0,[0,1,2,3]) else (if b5 then (0,[1,0,3,2]) else (1,[1,3,0,2]))) else (if b4 then (if b5 then (0,[0,1,3,2]) else (1,[0,3,1,2])) else (if b5 then (0,[0,1,3,2]) else (0,[3,0,1,2])))) else (if b3 then (if b4 then (if b5 then (0,[1,0,2,3]) else (1,[1,2,0,3])) else (if b5 then (0,[1,0,2,3]) else (0,[1,2,3,0]))) else (if b4 then (1,[0,1,3,2]) else (if b5 then (0,[1,0,3,2]) else (0,[1,3,0,2]))))) else (if b2 then (if b3 then (if b4 then (if b5 then (0,[0,1,2,3]) else (1,[0,2,1,3])) else (1,[0,1,2,3])) else (if b4 then (if b5 then (0,[0,1,2,3]) else (0,[0,2,3,1])) else (if b5 then (0,[0,1,3,2]) else (0,[0,3,1,2])))) else (if b3 then (if b4 then (if b5 then (0,[0,1,2,3]) else (0,[2,0,1,3])) else (if b5 then (0,[1,0,2,3]) else (0,[1,2,0,3]))) else (if b4 then (if b5 then (0,[0,1,2,3]) else (0,[0,2,1,3])) else (0,[0,1,2,3]))))))
theorem validated4 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    let R := bitsRel [b0,b1,b2,b3,b4,b5]
    let z := cert4 b0 b1 b2 b3 b4 b5
    z.1 < 2 ∧ z.2.Perm [0, 1, 2, 3] ∧
        table R z.2 = forms4 (c R [0, 1, 2, 3] 2) (c R [0, 1, 2, 3] 3) z.1 := by decide
theorem tiny4 (G : Graph) (sz : G.size = 4)  :
    ∃ i : Fin 2, Model G (forms4 (clique G 2) (clique G 3) i) := by
  obtain ⟨R,w⟩ := G
  change w.length = 4 at sz
  rcases w with _|⟨x0 ,_|⟨x1 ,_|⟨x2 ,_|⟨x3,_|⟨_,_⟩⟩⟩⟩⟩ <;> try simp at sz
  let S := bitsRel [(R.edge x0 x1),(R.edge x0 x2),(R.edge x1 x2),(R.edge x0 x3),(R.edge x1 x3),(R.edge x2 x3)]
  have eq : table S [0, 1, 2, 3] = table R [x0,x1,x2,x3] := by
    simp only [table,List.map_cons,List.map_nil,R.irr,R.sym x1 x0,R.sym x2 x0,R.sym x2 x1,R.sym x3 x0,R.sym x3 x1,R.sym x3 x2]
    rfl
  have a := countTable eq 2
  have b := countTable eq 3
  obtain ⟨lo,p,q⟩ := validated4 (R.edge x0 x1) (R.edge x0 x2) (R.edge x1 x2) (R.edge x0 x3) (R.edge x1 x3) (R.edge x2 x3)
  obtain ⟨v,pv,ev⟩ := reshuffle eq.symm p.symm
  refine ⟨⟨_,lo⟩,v,pv,ev.trans ?_⟩
  exact q.trans (by rw [a,b]; rfl)
end GP.Minimum
