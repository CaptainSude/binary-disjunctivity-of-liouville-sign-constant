import Liouville.TowerLaunch
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ W K c p : ℝ} {Y : ℕ} {L T : ℕ}
variable {D : Network ℝ I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {X : State D P Γ} {u : ℕ}
open ClusterPack Replicate
variable {n m : ℕ} {Pr : Finset ℕ}


/-- One finite scale. All path, separation and expansion tests refer to the
original graph. Local combinatorial inputs are needed only above the
density threshold. -/
structure Scenario (D : Network ℝ I G) (P : Subgroup (ℝ → G)) (Γ : Subgroup G) where
  sys : System P Γ
  Pr : Finset ℕ
  p : ℝ
  Y : ℕ
  L : ℕ
  T : ℕ
  J : ℕ
  K : ℝ
  τ : ℝ
  ρ : ℝ
  β : ℝ
  ξ : ℝ
  c : ℝ
  edges : ∀ i ∈ D.edges, Edge P Γ 1 (D.p i) (D.q i) (D.left i)
      (D.path (D.src i)) (D.path (D.dst i))
  window : Window D.vertices Pr p Y
  near : ∀ i ∈ D.edges, |D.p i*D.src i - D.q i*D.dst i| ≤ p/10
  growth : Growth D Y ((Pr.card:ℝ)^2) K τ ρ
  positive : 0 < Y ∧ 0 < Pr.card ∧ 0 < L ∧ 0 < T ∧ 0 < J
  signs : 0 < K ∧ 0 < c ∧ 0 < τ ∧ 0 < β ∧ 0 < ξ
  band : ∀ r ∈ Pr, L ≤ r
  loss : 4*(T:ℝ)*ξ ≤ 1
  ratio : 2*K*τ ≤ c
  range : τ ≤ K
  frontier : 16*K ≤ J*τ
  thin : 4*K*β ≤ ξ*τ
  remainder : ρ ≤ τ^2/(32*K)*β*Y*(Pr.card:ℝ)^2
  density : τ ≤ D.full.density ((Pr.card:ℝ)^2)
  initial : 2*c*D.full.mass Y ≤ D.full.density ((Pr.card:ℝ)^2)^2
  local_data : ∀ X : State D P Γ, τ ≤ X.A.density ((Pr.card:ℝ)^2) →
    Nonempty (Plan X Pr Y J β τ K)

namespace Scenario
variable (B : Scenario D P Γ)
structure Output (B : Scenario D P Γ) where
  M : ℕ
  η : ℝ → ℝ → G
  retained : Finset I
  fine : B.L^B.T ≤ M
  original : retained ⊆ D.edges
  count : B.τ^2/(2*B.K)*B.Y*(B.Pr.card:ℝ)^2 ≤ retained.card
  integral : ∀ v, η v ∈ valid P Γ 1
  edges : ∀ i ∈ retained, Edge P Γ M (D.p i) (D.q i) (D.left i)
      (D.path (D.src i)*η (D.src i)) (D.path (D.dst i)*η (D.dst i))

theorem lift : Nonempty B.Output := by
  obtain ⟨hy,hn,hl,ht,hj⟩ := B.positive
  obtain ⟨hk,hc,hτ,hb,hξ⟩ := B.signs
  have he : B.ξ ≤ 1 := by
    have hT : 1 ≤ (B.T:ℝ) := by exact_mod_cast ht
    nlinarith only [B.loss,hT,hξ]
  have hy' : 0 < (B.Y:ℝ) := by positivity
  have hw : 0 < (B.Pr.card:ℝ)^2 := by positivity
  have step (X : State D P Γ) (hd : B.τ ≤ X.A.density ((B.Pr.card:ℝ)^2)) :
      Alternative X B.L B.ξ ((B.Pr.card:ℝ)^2) := by
    obtain ⟨F⟩ := B.local_data X hd
    exact (F.launch B.growth hy hn hk hτ hb hd B.remainder B.window B.band B.near).alternative
      B.growth hy' hw hk B.range hτ hξ he B.thin hb hd hj B.frontier
  obtain ⟨M,η,E,hM,hE,hu,hη,hg⟩ := dense_tower B.sys B.edges hy' hw hl ht hk hc hτ
    hξ.le B.loss B.ratio B.density B.initial B.growth.inner step
  exact ⟨M,η,E,hM,hE,hu,hη,hg⟩
end Scenario
end
end Liouville.Tower
