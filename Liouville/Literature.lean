import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Liouville.MalcevBridge

/-!
Optional external results. None of these declarations is imported by the
core library. They specify the precise forms used by the accelerated proof.
See LITERATURE.md for references and conventions.
-/

namespace Liouville.Literature

/-- Statement 3 at https://math.mit.edu/~drew/grh/. -/
def GRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- The Dirichlet GRH result is used externally. -/
axiom levent : GRH

/-- Standard GRH explicit formula consequence, with the fixed-modulus
constant and strict upper endpoint used here. -/
axiom twisted_perron : GRH → Prefix.FormulaInput

/-- Tao and Teräväinen, odd logarithmically averaged Chowla, including
the classical single-site case. -/
axiom odd_chowla : OddInput

/-- Tao and Teräväinen, arXiv:2107.02158, Theorem 1.4, in interval
cube normalization with a sufficiently large fixed primorial. -/
axiom cramer_uniformity : ∀ k ≥ 4, DenseInput k

/-- Green and Tao, arXiv:1002.2028v3, Corollary 2.3, using GTZ.
Includes the bounded-complexity Malcev chart presentation detailed in
LITERATURE.md. -/
axiom indicator_inverse : ∀ k ≥ 4, IndicatorInverse k

theorem twisted_cancellation : Mellin.PrefixInput :=
  (twisted_perron levent).cancellation

theorem disjunctive_of_geometry
    (geometry : LatticeSieveCatalogs (ChartClass Malcev)) :
    Disjunctive number :=
  disjunctive_of_malcev odd_chowla (twisted_perron levent) cramer_uniformity
    indicator_inverse geometry

end Liouville.Literature
