import Liouville.RelativeLimit
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}
open Sieve

def Energy :=
  ∀ (A : Scales) (q D : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (a ε u : ℝ),
    0 < a → a < 1/4 → 0 < ε → u ∈ Set.Icc (0:ℝ) 1 →
    ∀ᶠ i in atTop, ∀ Q ∈ menu (whole (A.H i) a (1/4)), ∀ v : ℝ, |v| ≤ (A.X i:ℝ)^D →
      ∑ x ∈ Ico (A.X i) (2*A.X i), (rel χ v Q (A.X i) (A.H i) u x)^2 ≤
        ε*A.X i*(A.H i*mass Q)^2

theorem Energy.relative (h : Energy) : RelativeMean := by
  intro A m D hm χ a ε u ha hl he hu
  filter_upwards [h A m D hm χ a (ε^2) u ha hl (by positivity) hu] with i hi
  intro Q hQ v hv
  have hn := mass_nonneg Q
  have ht := sum_mul_sq_le_sq_mul_sq (Ico (A.X i) (2*A.X i)) (fun _ => (1:ℝ))
    (rel χ v Q (A.X i) (A.H i) u)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
    show 2*A.X i-A.X i = A.X i by omega] at ht
  apply le_of_sq_le_sq _ (by positivity)
  exact ht.trans ((mul_le_mul_of_nonneg_left (hi Q hQ v hv) (Nat.cast_nonneg _)).trans
    (le_of_eq (by ring)))

end
end Liouville.Characters

namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision

theorem disjunctive_of_energy_catalogs (odd : OddInput) (hψ : Explicit.PsiEstimate)
    (ht : Characters.Energy)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LatticeSieveCatalogs (ChartClass eligible)) :
    Disjunctive number :=
  disjunctive_of_bilinear_catalogs odd hψ ht.relative.bands inputs

end Liouville
