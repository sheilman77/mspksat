import MSP
import Lean.Util.CollectAxioms

/-!
# Proof dependencies

Print the dependencies of the named results, then check every theorem in the
proof module, including private auxiliary theorems. Any axiom outside the
allowlist fails the build. The audit also fails if the module cannot be found.
-/
open Lean

#print axioms MSP.strong_exists
#print axioms MSP.StrongSearch.extract_spec
#print axioms MSP.pickStrong_spec
#print axioms MSP.StrongHistory.selected_step
#print axioms MSP.StrongHistory.invariant
#print axioms MSP.StrongHistory.insertions
#print axioms MSP.StrongHistory.false_choices
#print axioms MSP.Trace.bounds
#print axioms MSP.mass_prune
#print axioms MSP.path_rate
#print axioms MSP.precision
#print axioms MSP.solve_cert
#print axioms MSP.solve_dyadic_bounded
#print axioms MSP.strong_msp
#print axioms MSP.matching_sampling
#print axioms MSP.strong_work

run_cmd do
  let env ← getEnv
  let mut st : CollectAxioms.State := {}
  let mut checked := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless m == `MSP do continue
    for nm in md.constNames do
      if wasOriginallyTheorem env nm then
        checked := checked + 1
        st := (((CollectAxioms.collect nm).run env).run st).2
  if checked == 0 then
    throwError "No theorem declarations found in the MSP module."
  for a in st.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"All {checked} MSP theorem declarations passed. Axioms used: {st.axioms}"
