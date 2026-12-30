module

public import Triple
public meta import Triple
public import Discard
public meta import Discard

@[expose] public section

/-! # Executable checks for the Section 5 selectors and the discarded mass test -/

namespace MSP.Fast.Examples
open Finset

/-- A binary sunflower with one shared variable. -/
def star (n : ℕ) : Form := (range n).image fun i => {(0,true),(i+1,false)}

/-- A ternary sunflower with a two-literal core. -/
def pairs (n : ℕ) : Form := (range n).image fun i => {(0,true),(1,false),(i+2,false)}

/-- A ternary sunflower with a one-literal core. -/
def singles (n : ℕ) : Form :=
  (range n).image fun i => {(0,true),(2*i+1,true),(2*i+2,false)}

/-- Selected petals, core size, clause size and distinct petal variables. -/
def summary (x : Pick) := x.map fun (A,C,c) =>
  (A.card,C.card,c,(scope (petals A C)).card)

-- For D = 2 the first two tests use strict signed-degree thresholds of 4.
-- The third test uses the inclusive threshold of 8 D³ = 64 and D² petals.
#guard summary (Triple.pick 2 (star 4)) == none
#guard summary (Triple.pick 2 (star 5)) == some (2,1,2,2)
#guard summary (Triple.pick 2 (pairs 4)) == none
#guard summary (Triple.pick 2 (pairs 5)) == some (2,2,3,2)
#guard summary (Triple.pick 2 (singles 63)) == none
#guard summary (Triple.pick 2 (singles 64)) == some (4,1,3,8)

-- The pruning count can be strictly smaller than the leaf count.
#guard discarded Triple.pick 2 1 (star 5) == 1
#guard discarded Triple.pick 2 2 (star 5) == 1
#guard (estimate Triple.pick 2 2 (star 5)).leaves == 2
#guard discarded Triple.pick 2 7 (star 5) == 0
#guard discarded Triple.pick 2 1 {∅} == 0
#guard discarded Triple.pick 2 1 ∅ == 0
#guard (estimate Triple.pick 2 7 (star 5)).value == exactCube (star 5)
#guard (estimate Triple.pick 2 8 (pairs 5)).value == exactCube (pairs 5)

end MSP.Fast.Examples
