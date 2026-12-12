import Liouville
import Lean.Util.CollectAxioms

open Lean

/- Run the same collector as #print axioms with one shared visited set.
Fail on any dependency outside the three allowed standard axioms. -/
run_elab do
  let env ← getEnv
  let mut roots := #[]
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`Liouville).isPrefixOf modName then
      roots := roots ++ data.constNames
  if roots.isEmpty then throwError "No project declarations found"
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected core dependency {ax}"
  logInfo m!"Checked {roots.size} project declarations including generated names. Axiom union {result.axioms}"

#print axioms Liouville.disjunctive_of_malcev
#print axioms Liouville.Tower.dense_tower
#check Liouville.disjunctive_of_malcev
#check Liouville.Tower.dense_tower

#print axioms Liouville.Tower.Scenario.lift
#print axioms Liouville.Tower.Series.graph
#print axioms Liouville.Tower.Priming.terminal
#print axioms Liouville.NilCatalog.disjunctive_of_transfer
#check Liouville.Tower.Scenario.lift
#check Liouville.NilCatalog.disjunctive_of_transfer
#print axioms Liouville.Tower.Model.Sequence.local_tower
#print axioms Liouville.NilCatalog.disjunctive_of_configurations
#check Liouville.Tower.Model.Sequence.local_tower
#check Liouville.NilCatalog.disjunctive_of_configurations

#print axioms Liouville.Coeff.removal
#print axioms Liouville.Coeff.Coupled.remove
#print axioms Liouville.Coeff.normalize
#print axioms Liouville.NilCatalog.disjunctive_of_reduced_geometry
#check Liouville.Coeff.removal
#check Liouville.Coeff.normalize
#check Liouville.NilCatalog.disjunctive_of_reduced_geometry

#print axioms Liouville.Tile.Scene.construct
#print axioms Liouville.Tile.TorusData.realize
#print axioms Liouville.Tile.nonabelian
#print axioms Liouville.NilCatalog.Initial.realize
#print axioms Liouville.NilCatalog.disjunctive_of_initial_geometry
#check Liouville.NilCatalog.Initial.realize
#check Liouville.NilCatalog.disjunctive_of_initial_geometry

#print axioms Liouville.Launch.make
#print axioms Liouville.Launch.Scheme.initial
#print axioms Liouville.Launch.initial_geometry
#print axioms Liouville.disjunctive_of_literature
#check Liouville.Launch.initial_geometry
#check Liouville.disjunctive_of_literature
