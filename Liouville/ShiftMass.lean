import Liouville.ShiftDense
import Liouville.SpectrumRanges

namespace Liouville.Collision.Graph
open Filter Topology
noncomputable section

/-- A positive proportion of the available edges, with a common dyadic
prime band and the given description of the overlap averages. -/
def Massive (M : ℕ → Mesh) : Prop :=
  Tendsto (fun i => (M i).Y) atTop atTop ∧ Tendsto (fun i => (M i).mesh) atTop (𝓝 0) ∧
  ∃ (B b D C : ℕ) (δ : ℝ) (P : ℕ → ℝ) (Q : ℕ → Finset ℕ), 0 < D ∧
    0 < δ ∧ Spectrum.Bands (fun i => (M i).Y) P Q ∧ ∀ᶠ i in atTop,
      Fine (M i) B ∧ Active (M i) ∧ CompatibleColors (M i) b D C ∧
      ∃ G : Graph (M i), G.Colored ∧ δ*(M i).Y*(G.band.card:ℝ)^2 ≤ G.totalEdges ∧
        (∀ v ∈ (M i).pairs, (M i).overlap v = G.avg v) ∧ G.band = Q i ∧ G.P = P i

/-- The counting argument supplies the occupied bins. The prime twists
supply the uniform mixing estimate on the same graphs. -/
theorem Massive.supplied {M : ℕ → Mesh} (h : Massive M) (ht : Spectrum.PrimeTwists) :
    Supplied M := by
  obtain ⟨hy,hm,B,b,D,C,δ,P,Q,hd,hδ,hl,hu⟩ := h
  obtain ⟨K,c,hk,hc,hf⟩ := ht _ P Q hy hl (B+1)
  have hp := Spectrum.spacing_pos
  have he : Tendsto (fun i => K*P i^(-c)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hc).comp hl.1).const_mul K
  refine ⟨hy,hm,B,b,D,C,(K*(1+1/Spectrum.spacing))^2/4,δ/2,δ/402,
    (fun i => 2*(K*P i^(-c))^2),hd,by positivity,by positivity,by positivity,?_,?_⟩
  · simpa using (he.pow 2).const_mul (2:ℝ)
  filter_upwards [hu,hf,hy.eventually (eventually_ge_atTop 1)] with i hi hi' hi''
  obtain ⟨ha,hd',hw,G,hg,hs,ho,hq,hp'⟩ := hi
  rw [← hq,← hp'] at hi'
  rw [← hp']
  exact ⟨by positivity,ha,hd',hw,G,hg,G.supply_of_density hδ hi'' hs,ho,
    (Spectrum.from_twists hi'' hk hi').mix⟩

end
end Liouville.Collision.Graph
