import Liouville.LaunchLocal
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ} {F : Set Row}
  {X H i q d j k : ℕ} {S Q : Finset ℕ} {p η δ : ℝ}

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY MalcevModel.group
variable {B : OrbitCharts} {m : MalcevModel B} {f : B.Y → ℝ} {K ε α : ℝ} {L : Finset (Test d)}

variable {D : ℕ}

def family (R : QuotientChart m D M) (f : B.Y → ℝ) : Set (Phase G) :=
  {w | ∃ g : ℝ → m.H, Closure.Poly m.coord m.degree g ∧
    w.path = R.π ∘ g ∧ w.row = sample m f g}

theorem promote {n : ℕ} {g : ℝ → m.H} (h : Closure.Poly m.coord n g)
    (hd : n ≤ D) : Closure.Poly m.coord D g := by
  intro i
  obtain ⟨z,hz,he⟩ := h i
  exact ⟨z, hz.trans hd, he⟩

end
end Liouville.Launch
