import MMT
import Lean.Util.CollectAxioms

/-!
# Check the trust boundary

This file is outside the library. Requiring named results here also catches a
missing import from the public entry point. For every declaration in the MMT
modules, including private helpers, check its transitive axiom dependencies.
-/
open Lean

#print axioms MMT.conjecture_3_8
#print axioms MMT.common_witness
#print axioms MMT.theorem_1
#print axioms MMT.entropy_gain
#print axioms MMT.endpoint_estimate
#print axioms MMT.endpoint_identity
#print axioms MMT.exact_partition_uniform
#print axioms MMT.optimal_partition
#print axioms MMT.fractionalBound_isLeast
#print axioms MMT.groupedBound_isLeast
#print axioms MMT.grouped_mixture
#print axioms MMT.comparison
#print axioms MMT.comparison_small
#print axioms MMT.Small.decompose_three
#print axioms MMT.Example.rate_eq
#print axioms MMT.star_apply
#print axioms MMT.star_cover
#print axioms MMT.star_exact
#print axioms MMT.grouped_strict
#print axioms MMT.Example.exact_values
#print axioms MMT.Example.unique_optimum
#print axioms MMT.Example.strict
#print axioms MMT.bounds_boxPow
#print axioms MMT.Example.ratio_tendsto
#print axioms MMT.comparison_four

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MMT).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constants do
        if let .axiomInfo _ := decl then
          throwError "Unexpected axiom declaration {decl.name} in {mod}"
        for ax in ← collectAxioms decl.name do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {mod}, used by {decl.name}"
        count := count + 1
  unless count > 0 do
    throwError "No MMT declarations were audited"
  logInfo m!"Checked {count} declarations from {modules} modules against the axiom allowlist."
