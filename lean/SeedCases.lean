import Seeds
namespace GP.Minimum
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
theorem kit10 : Seed 1 0 1 :=
  seed (fun _ => graph 1 (0)) (fun _ => {0})
    (by decide) (by decide) (by decide) (by decide)
theorem kit11 : Seed 1 1 4 :=
  seed (fun i => graph 4 (if i.val = 0 then 6 else 264)) (fun i => if i.val = 0 then {3} else {0})
    (by decide) (by decide) (by decide) (by decide)
theorem kit12 : Seed 1 2 5 :=
  seed (fun i => graph 5 (if i.val = 0 then 14 else if i.val = 1 then 266 else 280)) (fun i => if i.val = 0 then {4} else if i.val = 1 then {2} else {0})
    (by decide) (by decide) (by decide) (by decide)
theorem kit22 : Seed 2 2 5 :=
  seed (fun i => graph 5 (if i.val = 0 then 798 else if i.val = 1 then 33822 else 33558)) (fun i => if i.val = 0 then {0,4} else if i.val = 1 then {0,1} else {1,2})
    (by decide) (by decide) (by decide) (by decide)
theorem kit13 : Seed 1 3 5 :=
  seed (fun i => graph 5 (if i.val = 0 then 780 else if i.val = 1 then 30 else if i.val = 2 then 788 else 282)) (fun i => if i.val = 0 then {4} else if i.val = 1 then {1} else if i.val = 2 then {0} else {0})
    (by decide) (by decide) (by decide) (by decide)
theorem kit14 : Seed 1 4 6 :=
  seed (fun i => graph 6 (if i.val = 0 then 788 else if i.val = 1 then 312 else if i.val = 2 then 816 else if i.val = 3 then 282 else 30)) (fun i => if i.val = 0 then {5} else if i.val = 1 then {1} else if i.val = 2 then {0} else if i.val = 3 then {0} else {0})
    (by decide) (by decide) (by decide) (by decide)
theorem kit24 : Seed 2 4 6 :=
  seed (fun i => graph 6 (if i.val = 0 then 99902 else if i.val = 1 then 100154 else if i.val = 2 then 101174 else if i.val = 3 then 36158 else 3902)) (fun i => if i.val = 0 then {0,5} else if i.val = 1 then {0,3} else if i.val = 2 then {0,1} else if i.val = 3 then {0,1} else {0,1})
    (by decide) (by decide) (by decide) (by decide)
end GP.Minimum
