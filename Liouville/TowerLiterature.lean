import Liouville.TransferLiterature
import Liouville.NilCatalogInitial
import Liouville.LaunchFinish

namespace Liouville.Literature

/-- Pilatte, arXiv:2604.26564, Lemma A.1, linear congruences.
The sequential formulation and the two label maps are specified in
LITERATURE.md. -/
axiom pilatte_linear : GRH → Coeff.LinearInput

theorem pilatte_expansion (h : GRH) : Tower.ExpansionInput :=
  (pilatte_linear h).expansion

theorem normalize {G I : Type} [Group G] {Γ : Subgroup G}
    {P : Subgroup (ℝ → G)} {M : Tower.Model P Γ} (A : M.Sequence I) (C : Coeff.Chart M) :
    Nonempty (Coeff.Normalized A C) :=
  Coeff.normalize (twisted_perron levent).trivial.formula.pnt.inputs (pilatte_linear levent) A C

theorem disjunctive_of_reduced_geometry (geometry : NilCatalog.ReducedGeometry) :
    Disjunctive number :=
  NilCatalog.disjunctive_of_reduced_geometry odd_chowla (twisted_perron levent)
    cramer_uniformity indicator_inverse nilsequence_estimates equal_box_leibman
    (pilatte_linear levent) geometry

theorem local_tower {G I : Type} [Group G] {Γ : Subgroup G}
    {P : Subgroup (ℝ → G)} {M : Tower.Model P Γ} (A : M.Sequence I) :
    ∃ M₀ η E, A.Lifted M₀ η E :=
  A.local_tower (twisted_perron levent).trivial.formula.pnt.inputs (pilatte_expansion levent)

theorem disjunctive_of_configurations (geometry : NilCatalog.Geometry) :
    Disjunctive number :=
  NilCatalog.disjunctive_of_configurations odd_chowla (twisted_perron levent)
    cramer_uniformity indicator_inverse nilsequence_estimates equal_box_leibman
    (pilatte_expansion levent) geometry

theorem disjunctive_of_initial_geometry (geometry : NilCatalog.InitialGeometry) :
    Disjunctive number :=
  NilCatalog.disjunctive_of_initial_geometry odd_chowla (twisted_perron levent)
    cramer_uniformity indicator_inverse nilsequence_estimates equal_box_leibman
    (pilatte_linear levent) geometry

end Liouville.Literature

namespace Liouville.Literature

/-- Standard Mal'cev and BCH coordinates for the quotient by the
third lower central subgroup. See LITERATURE.md section 9. -/
axiom malcev_quotient : Launch.ChartInput

/-- Rational horizontal factorization with periodic right translates,
in subinterval form. See LITERATURE.md section 10. -/
axiom horizontal_factorization : Launch.FactorInput

/-- Matomäki, Radziwiłł, Tao, Teräväinen and Ziegler, Proposition 4.11,
in the common-window coordinates of LITERATURE.md section 11. -/
axiom local_nilsequence_sieve : Launch.SieveInput

theorem initial_geometry : NilCatalog.InitialGeometry :=
  Launch.initial_geometry (twisted_perron levent).trivial.formula.pnt.inputs
    malcev_quotient horizontal_factorization local_nilsequence_sieve

/-- Every finite binary word occurs arbitrarily far out in the
canonical base-two digits of the Liouville-sign constant. -/
theorem disjunctive : Disjunctive number :=
  disjunctive_of_literature odd_chowla (twisted_perron levent) cramer_uniformity
    indicator_inverse nilsequence_estimates equal_box_leibman (pilatte_linear levent)
    malcev_quotient horizontal_factorization local_nilsequence_sieve

theorem all_sign_patterns (k : ℕ) (w : Fin k → Bit) (N : ℕ) :
    ∃ n ≥ N, ∀ i : Fin k, sign (n + i.val + 1) = 1 - 2 * ((w i).val : ℝ) :=
  disjunctive_iff.mp disjunctive k w N

end Liouville.Literature
