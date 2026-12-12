import Liouville.PrefixBridge

namespace Liouville
open Filter Finset Residues Residues.Cyclic
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

/-- Coordinate data for a family of polynomial paths in one compact nilmanifold.
The law in coordinate i is addition plus a rational polynomial in strictly
earlier coordinates. The metric condition only asks for an upper bound. -/
structure MalcevModel (A : OrbitCharts) where
  H : Type
  [group : Group H]
  dim : ℕ
  coord : H ≃ (Fin dim → ℝ)
  origin : coord 1 = 0
  law : (i : Fin dim) → MvPolynomial (Fin i.val ⊕ Fin i.val) ℚ
  product : ∀ x y : H, ∀ i : Fin dim,
    coord (x*y) i = coord x i + coord y i +
      MvPolynomial.eval₂ (algebraMap ℚ ℝ)
        (Sum.elim (fun j : Fin i.val => coord x ⟨j.val,j.isLt.trans i.isLt⟩)
          (fun j : Fin i.val => coord y ⟨j.val,j.isLt.trans i.isLt⟩)) (law i)
  lattice : Subgroup H
  integral : ∀ x, x ∈ lattice ↔ ∀ i, ∃ z : ℤ, coord x i = (z:ℝ)
  project : H → A.Y
  onto : Function.Surjective project
  quotient : ∀ x y, project x = project y ↔ x⁻¹*y ∈ lattice
  metric_bound : ∃ C : ℝ, 0 < C ∧ ∀ x y : H,
    dist (project x) (project y) ≤ C * ∑ i, |coord (x*y⁻¹) i|
  degree : ℕ
  paths : ∀ p ∈ A.paths, ∃ g : ℕ → H, p = project ∘ g ∧
    ∀ i, ∃ f : Polynomial ℝ, f.natDegree ≤ degree ∧ ∀ n : ℕ, coord (g n) i = f.eval (n:ℝ)

def Malcev (A : OrbitCharts) := Nonempty (MalcevModel A)

structure IndicatorSchedule where
  chart : ℕ → OrbitCharts
  model : ∀ j, Malcev (chart j)
  populated : ∀ j, (chart j).paths.Nonempty
  bound : ℕ → ℝ
  nonnegative : ∀ j, 0 ≤ bound j

def IndicatorSchedule.reads (D : IndicatorSchedule) (T : ℕ) (b : ℕ → Bool) :=
  ∀ j : ℕ, 1 ≤ j → ∃ g ∈ (D.chart j).family (D.bound j),
    ∑ i ∈ range T, |bitReal (b i)-g i|^2 ≤ T*(1/(j:ℝ))^2

def IndicatorInverse (k : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ D : IndicatorSchedule,
    ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ _ : NeZero N, N.Prime →
      10*k*T ≤ N → N ≤ 20*k*T → ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) →
      δ^(2^k) * cube k (pad T (fun _ => 1) : ZMod N → ℝ) < cube k (pad T f : ZMod N → ℝ) →
      ∃ b, D.reads T b ∧ c*T ≤ |∑ i ∈ range T, Cyclic.indicator b i*f i|

end
end Liouville
