import Liouville.TowerCluster
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {P : Subgroup (ℝ → G)} {s p q : ℕ}

theorem simultaneous (H : System P Γ) (hm : 0 < M) (hr : 0 < r)
    {ι : Type} [Nonempty ι] (X : ℝ → G)
    (s : ι → ℕ) (Z E γ : ι → ℝ → G)
    (hs : ∀ i, 0 < s i) (hc : ∀ i, (s i).Coprime r)
    (hg : ∀ i, γ i ∈ valid P Γ M)
    (links : ∀ i, scale (s i) X = E i * scale r (Z i) * γ i)
    (cluster : ∀ i j, ∃ L T : ℝ → G, T ∈ level Γ M ∧
      scale (s j) (Z i) = L * scale (s i) (Z j) * T ∧
      Rigid Γ (scale (s i) (scale (s j) X))
        (scale (s j) (E i) * scale r L * (scale (s i) (E j))⁻¹)) :
    ∃ θ ∈ valid P Γ M, ∀ i, γ i * scale (s i) θ ∈ level Γ (M*r) ∧
      scale (s i) (X*θ) = E i * scale r (Z i) * (γ i * scale (s i) θ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨θ,ht,h₁⟩ := H.first hm hr (hs i) (hc i) (hg i)
  have he (j : ι) : scale (s j) (X*θ) = E j * scale r (Z j) * (γ j * scale (s j) θ) := by
    rw [map_mul,links,mul_assoc]
  refine ⟨θ,ht,fun j => ⟨?_,he j⟩⟩
  obtain ⟨L,T,hT,hz,hu⟩ := cluster i j
  apply cluster_transfer H hm hr (hs i) (hc i) (he i) (he j) hz h₁
    ((valid P Γ M).mul_mem (hg j) (H.scaled ht (hs j))) hT
  rw [map_mul,map_mul]
  exact hu.adjusted (level_one hm (level_scale (level_scale ht.2 (s j)) (s i)))
end
end Liouville.Tower
