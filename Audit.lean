module

import all Actual
import all Discard
import all Full
import all Joint
import all JointModel
import all JointWork
import all MSP
import all MSPModel
import all Precision
import all PriceInput
import all Race
import all Rates
import all Reverse
import all Scale
import all Sharp
import all Solution
import all Subpower
import all TableCost
import all TreeRate
import all Triple
import all Uniform
import all UniformModel

import Lean.Util.CollectAxioms
import Lean.OriginalConstKind

/-!
# Audit the full proof closure

Check every theorem in every local proof and model module, including
private declarations, generated theorems, and the solution wrappers.
The independent statement template and executable tests do not enter
the solution dependency graph.
-/
open Lean

#print axioms MSPSubmission.precision_main
#print axioms MSPSubmission.sunflower
#print axioms MSPSubmission.main_result
#print axioms MSPSubmission.conditional_work
#print axioms MSPSubmission.uniform
#print axioms MSPSubmission.width_three
#print axioms MSPSubmission.exact_count
#print axioms MSPSubmission.qualitative
#print axioms MSPSubmission.joint_accuracy
#print axioms MSPSubmission.joint_work
#print axioms MSP.Fast.run_with_counter
#print axioms MSP.Fast.overhead_bound
#print axioms MSP.Triple.paths
#print axioms MSP.Reverse.matching_count
#print axioms MSP.Joint.mean_uniform
#print axioms MSP.Joint.variance_uniform
#print axioms MSP.Joint.rationalEstimate_cast

run_cmd do
  let env ← getEnv
  let expected : Array Name := #[`Actual, `Discard, `Full, `Joint, `JointModel, `JointWork, `MSP, `MSPModel, `Precision, `PriceInput, `Race, `Rates, `Reverse, `Scale, `Sharp, `Solution, `Subpower, `TableCost, `TreeRate, `Triple, `Uniform, `UniformModel]
  let mut deps : Array Name := #[]
  let mut seen : Array Name := #[]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if m == `Challenge then
      throwError "The statement template entered the proof graph"
    unless expected.contains m do continue
    seen := seen.push m
    for nm in md.constNames do
      if wasOriginallyTheorem env nm then
        checked := checked + 1
        for ax in (← collectAxioms nm) do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {nm}"
          if !deps.contains ax then deps := deps.push ax
  for m in expected do
    unless seen.contains m do throwError "Missing proof module {m}"
  if checked == 0 then throwError "No theorem declarations found"
  logInfo m!"All {checked} theorem declarations in {seen.size} modules passed. Axioms used: {deps}"
