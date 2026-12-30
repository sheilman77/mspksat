module

public import MSP
public meta import MSP

@[expose] public section

/-!
# Executable tests

Small cutoffs let us exercise both branches. The asymptotic parameter
selection is proved separately. None of the proofs import these tests.
-/
open MSP Finset

namespace Examples

def small (k D K : ℕ) (F : Form) : ℚ := (estimate (pickStrong k) D K F).value

-- A star with n clauses of the form x₀ ∨ xᵢ. At k = D = 2, the threshold
-- is 40 and h₂ = 10. A degree of 41 triggers a split, while 40 does not.
def pairClause (i : ℕ) : Clause := {(0,true),(i+1,true)}
def star (n : ℕ) : Form := (range n).image pairClause
def summary (x : Pick) := x.map fun (A,C,c) =>
  (A.card,C.card,c,(scope (petals A C)).card)

-- Lemma 2.1. The ten negative occurrences at width three outnumber
-- the nine positive ones globally, but only the binary clauses qualify.
def mixedWidth : Form := star 9 ∪ (range 10).image
  (fun i => ({(0,false),(2*i+10,true),(2*i+11,true)} : Clause))
#guard (StrongSearch.extract mixedWidth 2 2 0).2 == ({(0,true)} : Clause)

#guard strongH 2 2 2 == 10
#guard strongCut 2 10 == 40
#guard pickStrong 2 2 (star 40) == none
#guard summary (pickStrong 2 2 (star 41)) == some (10,1,2,10)
#guard small 2 2 2 (star 41) == 1/2
#guard (estimate (pickStrong 2) 2 2 (star 41)).calls == 3

-- Two disjoint clauses have exact satisfying fraction 9/16. The smaller
-- packing cutoff prunes this formula, and the larger one retains it.
def twoPairs : Form := {{(0,true),(1,false)}, {(2,false),(3,true)}}
#guard exactCube twoPairs == 9/16
#guard small 2 2 2 twoPairs == 0
#guard small 2 2 3 twoPairs == 9/16

-- Constants, tautologies, conflicting units and subsumption.
def smallCases : List Form :=
  [∅, {∅}, {{(2,true),(2,false)}}, {{(1,true)},{(1,false)}},
   {{(0,true)}, pairClause 1}, {{(0,true)}, {(1,false)}}]
#guard smallCases.all (fun F => small 2 2 4 F == exactCube F)

-- All 256 families of the eight nonempty clean clauses on two variables.
def universe2 : Form :=
  {{(0,true)},{(0,false)},{(1,true)},{(1,false)},
   {(0,true),(1,true)}, {(0,false),(1,true)}, {(0,true),(1,false)}, {(0,false),(1,false)}}
def cases2 := universe2.powerset
#guard cases2.card == 256
#guard decide (∀ F ∈ cases2, small 2 2 4 F = exactCube F)

end Examples
