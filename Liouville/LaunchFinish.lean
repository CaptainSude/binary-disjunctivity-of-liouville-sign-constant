import Liouville.LaunchMake
import Liouville.LaunchInitial

namespace Liouville.Launch
open NilCatalog Residues.Cyclic

/-- The local inputs apply to arbitrary polynomial paths on a single
nilmanifold. The prime band and the original graph are constructed here. -/
theorem initial_geometry (pnt : PrimeAsymptotics)
    (cs : ChartInput) (fac : FactorInput) (sv : SieveInput) : InitialGeometry := by
  intro B m K hk f hf hm q hq hl U η δ he hd
  obtain ⟨G,inst,P,Γ,M,⟨A⟩⟩ := make cs fac sv hk hf hm he hq
  exact A.initial pnt hm hq hl U he hd

end Liouville.Launch

namespace Liouville
open NilCatalog

/-- All outside results are arguments of the core theorem. See LITERATURE.md
for their statements, sources and changes of coordinates. -/
theorem disjunctive_of_literature (odd : OddInput) (h : Prefix.FormulaInput)
    (dense : ∀ k ≥ 4, DenseInput k) (inverse : ∀ k ≥ 4, IndicatorInverse k)
    (hc : LiteratureInput) (hl : LeibmanInput) (hp : Coeff.LinearInput)
    (cs : Launch.ChartInput) (fac : Launch.FactorInput) (sv : Launch.SieveInput) :
    Disjunctive number :=
  disjunctive_of_initial_geometry odd h dense inverse hc hl hp
    (Launch.initial_geometry h.trivial.formula.pnt.inputs cs fac sv)

end Liouville
