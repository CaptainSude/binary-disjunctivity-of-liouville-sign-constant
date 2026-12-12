import Liouville.NilCatalogLiterature
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY


namespace Family
variable (D : Family)

/-- GTZ inverse theorem for 1-bounded functions, threshold on the
normalized cube average. Taking a real or imaginary part gives real rows. -/
def UnitInverse (k : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∃ c ρ, 0 < ρ ∧ ∀ᶠ L : ℕ in atTop,
    ∀ f : Fin L → ℝ, (∀ t, |f t| ≤ 1) → δ < gauge k f ^ (2^k) →
    ∃ g ∈ D.rows c, ρ ≤ |Interval.corr f g|

theorem inverse {k : ℕ} (hk : 0 < k) (h : D.UnitInverse k) : D.InverseInput k := by
  intro R ζ hR hζ
  obtain ⟨c,ρ,hρ,hc⟩ := h (ζ/R^(2^k)) (by positivity)
  refine ⟨c,ρ*R,by positivity,?_⟩
  filter_upwards [hc] with L hL
  intro f hf hu
  let b : Fin L → ℝ := fun i => f i / R
  have hb (t : Fin L) : |b t| ≤ 1 := by
    rw [show b t = f t / R from rfl,abs_div,abs_of_pos hR]
    exact (div_le_one hR).mpr (hf t)
  have he : gauge k b ^ (2^k) = (gauge k f ^ (2^k))/R^(2^k) := by
    rw [gauge_power hk,gauge_power hk,div_right_comm]
    simp [Interval.diagonal,Interval.mixed,b,prod_div_distrib,Interval.Vertex,sum_div]
  obtain ⟨g,hg,hg'⟩ := hL b hb (by rw [he]; exact div_lt_div_of_pos_right hu (by positivity))
  refine ⟨g,hg,?_⟩
  have hz : Interval.corr b g = Interval.corr f g / R := by
    rw [Interval.corr,Interval.corr,div_right_comm]
    simp [b,div_mul_eq_mul_div,sum_div]
  rw [hz,abs_div,abs_of_pos hR] at hg'
  exact (le_div_iff₀ hR).mp hg'
end Family

/-- A standard hierarchy of finite products of compact filtered
nilmanifolds, closed under translations of the polynomial variable,
containing the circle factor, with direct and inverse estimates. -/
def LiteratureInput :=
  ∀ A : OrbitCharts, Malcev A → ∀ K : ℝ, 0 ≤ K →
    ∃ (D : Family) (k c : ℕ), 2 ≤ k ∧ A.family K ⊆ D.rows c ∧
      D.Segments ∧ D.Shifts ∧ D.DualInput k ∧ D.UnitInverse k

theorem LiteratureInput.complexity (h : LiteratureInput) : ComplexityInput := by
  intro A ha K hk
  obtain ⟨D,k,c,hu,hr,h₁,h₂,h₃,h₄⟩ := h A ha K hk
  exact ⟨D,k,c,hu,hr,D.clocks h₁,h₂,D.direct h₃,D.inverse (by omega) h₄⟩
end
end Liouville.NilCatalog
