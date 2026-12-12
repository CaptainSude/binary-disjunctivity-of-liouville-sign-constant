import Liouville.GeometryLiterature
import Liouville.NilCatalogFinish

namespace Liouville.Literature

/-- The transfer from clean polynomial windows to the geometric data
before and after the local tower remains an explicit hypothesis. -/
theorem disjunctive_of_transfer (geometry : NilCatalog.Transfer) :
    Disjunctive number :=
  NilCatalog.disjunctive_of_transfer odd_chowla (twisted_perron levent)
    cramer_uniformity indicator_inverse nilsequence_estimates equal_box_leibman geometry

end Liouville.Literature
