import Liouville.SieveDivision
namespace Liouville.Sieve
open Finset Collision Filter Topology
noncomputable section

variable {A : Mesh} {η δ κ : ℝ}

def retained (G : Graph A) (D : Packet A.S η) :=
  (A.S ×ˢ G.band).filter fun a => η/4*D.H*(1/(a.2:ℝ)) < |D.down a.1 a.2|

def LocalOutput (G : Graph A) (η δ κ : ℝ) :=
  ∃ D : Packet A.S η, G.band = D.chosen ∧ δ*A.Y ≤ A.S.card ∧
    ∃ bad : Finset ℕ, (bad.card:ℝ) ≤ (η/16*δ)*A.Y/4 ∧
      ∀ j ∈ Graph.bins A, j ∉ bad → (η/16*δ)/804*G.band.card ≤ G.hits (retained G D) j →
        κ*(G.band.card:ℝ)^2 ≤ G.edgeCount j

theorem LocalOutput.supply {G : Graph A} (h : LocalOutput G η δ κ) (he : 0 < η) :
    G.Supply (η/16*δ) κ := by
  obtain ⟨D,hg,hs,bad,hb,hl⟩ := h
  refine ⟨retained G D,bad,filter_subset _ _,?_,hb,hl⟩
  have hu : D.selected ⊆ retained G D := by
    intro a ha
    exact mem_filter.mpr ⟨by rw [hg]; exact (mem_filter.mp ha).1,D.selected_corr ha⟩
  apply le_trans _ (Nat.cast_le.mpr (card_le_card hu))
  rw [hg]
  apply le_trans _ D.selected_size.le
  rw [mul_assoc (η/16) δ]
  gcongr

def Construction (M : ℕ → Mesh) :=
  Tendsto (fun i => (M i).Y) atTop atTop ∧ Tendsto (fun i => (M i).mesh) atTop (𝓝 0) ∧
  ∃ (B b D C : ℕ) (K η δ κ : ℝ) (ε : ℕ → ℝ), 0 < D ∧ 0 < K ∧ 0 < η ∧ 0 < δ ∧
    0 < κ ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 ≤ ε i ∧
      Graph.Fine (M i) B ∧ Graph.Active (M i) ∧ CompatibleColors (M i) b D C ∧
      ∃ G : Graph (M i), G.Colored ∧ LocalOutput G η δ κ ∧
        (∀ v ∈ (M i).pairs, (M i).overlap v = G.avg v) ∧ G.ContinuousMix (B+1) K (ε i)

theorem Construction.supplied {M : ℕ → Mesh} (h : Construction M) : Graph.Supplied M := by
  obtain ⟨hy,hm,B,b,D,C,K,η,δ,κ,ε,hd,hk,he,hδ,hc,hl,hu⟩ := h
  refine ⟨hy,hm,B,b,D,C,K,η/16*δ,κ,ε,hd,hk,by positivity,hc,hl,?_⟩
  filter_upwards [hu] with i hi
  obtain ⟨hp,hf,ha,hw,G,hg,hs,ho,hmix⟩ := hi
  exact ⟨hp,hf,ha,hw,G,hg,hs.supply he,ho,hmix⟩

end
end Liouville.Sieve
