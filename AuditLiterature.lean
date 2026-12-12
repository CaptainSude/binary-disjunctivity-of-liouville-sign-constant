import Liouville.TowerLiterature
import Lean.Util.CollectAxioms

#print Liouville.Literature.GRH
#print Liouville.Literature.levent
#print Liouville.Literature.twisted_perron
#print Liouville.Literature.odd_chowla
#print Liouville.Literature.cramer_uniformity
#print Liouville.Literature.indicator_inverse
#print axioms Liouville.disjunctive_of_malcev
#print axioms Liouville.Literature.twisted_cancellation
#print axioms Liouville.Literature.disjunctive_of_geometry
#check Liouville.Literature.disjunctive_of_geometry
#print Liouville.LatticeSieveCatalogs
#print Liouville.LatticeSieveStep

#print Liouville.Literature.nilsequence_estimates
#print Liouville.NilCatalog.LiteratureInput
#print Liouville.NilCatalog.Family.DualInput
#print Liouville.NilCatalog.Family.UnitInverse
#print Liouville.Literature.equal_box_leibman
#print Liouville.NilCatalog.LeibmanInput
#print Liouville.NilCatalog.LeibmanModel
#print axioms Liouville.Literature.disjunctive_of_positive
#print axioms Liouville.Literature.disjunctive_of_transfer
#check Liouville.Literature.disjunctive_of_transfer
#print Liouville.NilCatalog.Transfer
#print Liouville.NilCatalog.Passage
#print Liouville.Tower.Series
#print Liouville.Tower.Scenario
#print Liouville.Tower.Plan
#print Liouville.Tower.Series.Realized
#print Liouville.Tower.Series.Paint
#print Liouville.Tower.Series.Trace

#print Liouville.Literature.pilatte_expansion
#print Liouville.Tower.ExpansionInput
#print axioms Liouville.Literature.local_tower
#check Liouville.Literature.local_tower
#print Liouville.Tower.Model
#print Liouville.Tower.Model.Region
#print Liouville.Tower.Model.Sequence
#print Liouville.Tower.Model.Sequence.Lifted
#print axioms Liouville.Literature.disjunctive_of_configurations
#check Liouville.Literature.disjunctive_of_configurations
#print Liouville.NilCatalog.Geometry
#print Liouville.NilCatalog.Configurations

#print Liouville.Literature.pilatte_linear
#print Liouville.Coeff.LinearInput
#print axioms Liouville.Literature.normalize
#check Liouville.Literature.normalize
#print Liouville.Coeff.Chart
#print Liouville.Coeff.Rescaled
#print Liouville.Coeff.Normalized
#print Liouville.Coeff.Reduced
#print Liouville.Coeff.Paint
#print axioms Liouville.Literature.disjunctive_of_reduced_geometry
#check Liouville.Literature.disjunctive_of_reduced_geometry
#print Liouville.NilCatalog.AfterReduction
#print Liouville.NilCatalog.ReducedGeometry

#print axioms Liouville.Literature.disjunctive_of_initial_geometry
#check Liouville.Literature.disjunctive_of_initial_geometry
#print Liouville.NilCatalog.InitialGeometry
#print Liouville.NilCatalog.Initial
#print Liouville.Tile.Aligned
#print Liouville.Tile.Excluded
#print Liouville.Tile.TorusData
#print Liouville.Tile.Sampled

#print Liouville.Literature.malcev_quotient
#print Liouville.Launch.ChartInput
#print Liouville.Launch.QuotientChart
#print Liouville.Launch.character
#print Liouville.Literature.horizontal_factorization
#print Liouville.Launch.FactorInput
#print Liouville.Launch.Mixture
#print Liouville.Literature.local_nilsequence_sieve
#print Liouville.Launch.SieveInput
#print Liouville.Launch.Comparable
#print axioms Liouville.Literature.initial_geometry
#check Liouville.Literature.initial_geometry
#print Liouville.omega
#print Liouville.bit
#print Liouville.number
#print Liouville.Disjunctive
#print axioms Liouville.Literature.disjunctive
#check Liouville.Literature.disjunctive
#check Liouville.Literature.all_sign_patterns

/- Check the conclusion again with the definitions of the bits, the real
number and disjunctivity unfolded. -/
example (k : ℕ) (w : Fin k → Fin 2) (N : ℕ) :
    ∃ n ≥ N, ∀ i : Fin k,
      Real.digits (Real.ofDigits (fun j : ℕ =>
        (⟨(j+1).primeFactorsList.length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)))
        2 (n + i.val) = w i :=
  Liouville.Literature.disjunctive k w N

open Lean in
run_elab do
  let expected := #[`propext, `Classical.choice, `Quot.sound,
    `Liouville.Literature.levent, `Liouville.Literature.twisted_perron,
    `Liouville.Literature.odd_chowla, `Liouville.Literature.cramer_uniformity,
    `Liouville.Literature.indicator_inverse, `Liouville.Literature.nilsequence_estimates,
    `Liouville.Literature.equal_box_leibman, `Liouville.Literature.pilatte_linear,
    `Liouville.Literature.malcev_quotient, `Liouville.Literature.horizontal_factorization,
    `Liouville.Literature.local_nilsequence_sieve]
  let actual ← collectAxioms `Liouville.Literature.disjunctive
  for ax in actual do
    unless expected.contains ax do throwError "Unexpected endpoint dependency {ax}"
  for ax in expected do
    unless actual.contains ax do throwError "Missing endpoint dependency {ax}"
  logInfo "The endpoint has exactly the three standard axioms and the eleven documented external dependencies."
