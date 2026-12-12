import Liouville.SpectrumTwist
namespace Liouville.Spectrum
open Collision Sieve Filter Topology Finset
noncomputable section

def Bands (Y P : ℕ → ℝ) (Q : ℕ → Finset ℕ) :=
  Tendsto P atTop atTop ∧
  (∀ d : ℕ, ∀ᶠ i in atTop, (Real.log (Y i))^d ≤ P i) ∧
  ∀ᶠ i in atTop, ∀ p : ℕ, p ∈ Q i ↔ Nat.Prime p ∧ P i ≤ p ∧ (p:ℝ) < 2*P i

def PrimeTwists :=
  ∀ (Y P : ℕ → ℝ) (Q : ℕ → Finset ℕ), Tendsto Y atTop atTop → Bands Y P Q →
    ∀ D : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ i in atTop, TwistEstimate (Q i) (Y i) (P i) C c D

def Ranges (M : ℕ → Mesh) :=
  Tendsto (fun i => (M i).Y) atTop atTop ∧ Tendsto (fun i => (M i).mesh) atTop (𝓝 0) ∧
  ∃ (B b D C : ℕ) (η δ κ : ℝ) (P : ℕ → ℝ) (Q : ℕ → Finset ℕ), 0 < D ∧
    0 < η ∧ 0 < δ ∧ 0 < κ ∧ Bands (fun i => (M i).Y) P Q ∧ ∀ᶠ i in atTop,
      Graph.Fine (M i) B ∧ Graph.Active (M i) ∧ CompatibleColors (M i) b D C ∧
      ∃ G : Graph (M i), G.Colored ∧ LocalOutput G η δ κ ∧
        (∀ v ∈ (M i).pairs, (M i).overlap v = G.avg v) ∧ G.band = Q i ∧ G.P = P i

theorem Ranges.construction {M : ℕ → Mesh} (h : Ranges M) (ht : PrimeTwists) :
    Construction M := by
  obtain ⟨hy,hm,B,b,D,C,η,δ,κ,P,Q,hd,he,hδ,hc,hl,hu⟩ := h
  obtain ⟨K,c,hk,hc',hf⟩ := ht _ P Q hy hl (B+1)
  have hp := spacing_pos
  refine ⟨hy,hm,B,b,D,C,K*(1+1/spacing),η,δ,κ,(fun i => K*P i^(-c)),hd,by positivity,
    he,hδ,hc,?_,?_⟩
  · simpa using ((tendsto_rpow_neg_atTop hc').comp hl.1).const_mul K
  filter_upwards [hu,hf,hy.eventually (eventually_ge_atTop 1)] with i hi hi' hi''
  obtain ⟨ha,hd',hw,G,hg,hs,ho,hq,hp'⟩ := hi
  rw [← hq,← hp'] at hi'
  rw [← hp']
  have := G.positive
  exact ⟨by positivity,ha,hd',hw,G,hg,hs,ho,from_twists hi'' hk hi'⟩
end
end Liouville.Spectrum
