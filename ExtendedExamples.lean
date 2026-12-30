module
import FastExamples
meta import FastExamples
import Full
meta import Full
import Race
meta import Race

/-!
Small regression tests. They use explicit test parameters. The existential
thresholds in the asymptotic statements can be much larger.
-/
namespace MSP.Tests
open Finset

def lit : Form := {{(0,true)}}
def pair : Form := {{(0,true),(1,true)}}
def opposite (i : Fin 2) : Form := {{(0, i.val == 0)}}
def same (_ : Fin 2) : Form := lit
def xorScore (I : Joint.Mask 2) : ℚ := if I.card = 1 then 7 else -3
def emptyFamily (i : Fin 0) : Form := Fin.elim0 i

-- Two dependent, nonconstant formulas. XOR is constant in both tests.
#guard Joint.rationalEstimate 5 exactCube same xorScore == -3
#guard Joint.rationalEstimate 5 exactCube opposite xorScore == 7
#guard Joint.rationalEstimate 1 exactCube emptyFamily (fun _ => 17) == 17
#guard (Joint.table exactCube same).length == 4
#guard (Joint.table exactCube emptyFamily).length == 1
#guard Joint.budget 2 5 == 54
#guard Joint.inputSize same == 7
#guard Joint.inputSize emptyFamily == 2
-- The negative term in inclusion-exclusion retains 1/4 - 1/9 of the false pattern.
-- The normalized answer is 19/8, within the variance budget of the true mean 2.
#guard Joint.rationalEstimate 2 exactCube (fun (_ : Fin 1) => pair)
  (fun I => if I.card = 0 then -1 else 3) == (19/8 : ℚ)

-- The three reductions at nontrivial error, including negative input.
#guard Reverse.recover .lower 2 (3/4-1/8) == 3
#guard Reverse.recover .twoSided 2 (3/4+1/16) == 3
#guard Reverse.recover .variance 2 (3/4-1/32) == 3
#guard Reverse.recover .twoSided 2 (-1/16) == 0
#guard Reverse.count .lower (fun _ => exactCube) pair == 3
#guard Reverse.count .variance (fun _ => exactCube) (∅ : Form) == 1

-- With k = 1 and B = 2 the unscaled tolerance would accept the first trial.
-- The scaled tolerance accepts the second trial at equality (1/4).
def units2 : Form := {{(0,true)}, {(1,true)}}
#guard Fast.passes 1 2 (pickStrong 1) 2 units2 0 == false
#guard Fast.passes 1 2 (pickStrong 1) 2 units2 1 == true
#guard (Fast.run (pickStrong 1) 1 1 0 2 units2).value == 0

-- Exercise a failing first cutoff and the successful second one.
#guard Fast.passes 3 2 Triple.pick 2 lit 0 == false
#guard Fast.passes 3 2 Triple.pick 2 lit 1 == true
#guard Fast.firstSuccess (Fast.passes 3 2 Triple.pick 2 lit) 4 == some 1
#guard Fast.firstSuccess (fun _ => false) 4 == none
#guard Fast.firstSuccess (fun _ => true) 4 == some 0
#guard Fast.index Triple.pick 3 3 0 2 lit == 1
#guard (Fast.run Triple.pick 3 3 0 2 lit).value == 1/2
#guard (Fast.run (pickStrong 2) 2 1 0 10 pair).value == 3/4
#guard Race.answer (2,1) (fun _ => 1) 2 2 pair == 3/4

end MSP.Tests
