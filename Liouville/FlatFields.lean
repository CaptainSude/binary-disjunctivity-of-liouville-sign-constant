import Liouville.HorizontalExclusion
namespace Liouville.Collision
open Filter
noncomputable section

structure FlatFields (G : ℕ → Mesh) (b n : ℕ) (K : ℝ) where
  nonneg : 0 ≤ K
  w : ∀ i, Fin (G i).V → Fin b → ℝ
  data : ∀ i v x, x ∈ (G i).S → Axis (G i) v x b n K (w i v)

namespace FlatFields
variable {G : ℕ → Mesh} {b n : ℕ} {K : ℝ} (D : FlatFields G b n K)

def Tracks :=
  ∃ (τ : ℝ) (N : ℕ) (s : ∀ i, Mesh.Selection (G (i+N))), 0 < τ ∧
    (∀ i, (s i).dense τ) ∧ ∀ R : ℝ, 1 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
    ∀ᶠ i in atTop, ∀ x, ∀ hx : x ∈ (s i).T, ∀ t u : ℝ, |t| ≤ R → |u| ≤ R →
      let a := (D.data (i+N) (s i).v x ((s i).inside hx)).a
      ∀ j, |(a t - a u - (t-u) • D.w (i+N) (s i).v) j| ≤ L*|t-u|

theorem tracks (hp : Mesh.Propagation G) : D.Tracks := by
  obtain ⟨τ,N,s,hτ,hd,hu⟩ := hp
  obtain ⟨r,hr,hc⟩ := hu n
  refine ⟨τ,N,s,hτ,hd,fun R hR => ⟨uniformCost r R K n,?_,?_⟩⟩
  · exact cost_nonneg (half_pos hr) (by linarith) D.nonneg n
  filter_upwards [hc R hR] with i hi
  intro x hx t u ht hu
  exact (D.data _ _ x ((s i).inside hx)).linear D.nonneg (hi x hx) ht hu

end FlatFields
end
end Liouville.Collision
