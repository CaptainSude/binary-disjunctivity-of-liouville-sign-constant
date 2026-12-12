import Liouville.Literature
import Liouville.NilCatalogInputs

/-!
Optional literature boundary for the analytic reductions. The axioms below
package standard corollaries in this project's coordinate conventions.
LITERATURE.md specifies the unchecked translations. These inputs do not
supply short-interval Liouville cancellation or the positive-dimensional step.
-/
namespace Liouville.Literature

/-- GTZ inverse theorem and linearization, Green–Tao dual approximation,
with the hierarchy of finite products and the circle factor. -/
axiom nilsequence_estimates : NilCatalog.LiteratureInput

/-- Green–Tao quantitative Leibman theorem on equal-sided boxes
with rational subgroup and Mal'cev coordinate conventions. -/
axiom equal_box_leibman : NilCatalog.LeibmanInput

theorem disjunctive_of_positive (step : NilCatalog.PositiveStep) :
    Disjunctive number :=
  disjunctive_of_geometry
    (NilCatalog.catalogs nilsequence_estimates.complexity equal_box_leibman step)

end Liouville.Literature
