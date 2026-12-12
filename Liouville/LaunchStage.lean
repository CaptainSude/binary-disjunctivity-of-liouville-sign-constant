import Liouville.LaunchScheme
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ} {F : Set Row}
  {X H i q d j k : ℕ} {S Q : Finset ℕ} {p η δ : ℝ}

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY MalcevModel.group
variable {B : OrbitCharts} {m : MalcevModel B} {f : B.Y → ℝ} {K ε α : ℝ} {L : Finset (Test d)}

variable {W : Set (Phase G)}
def Outside (L : Finset (Test d)) (X H : ℕ) (p α : ℝ) :=
  ∀ B : Finset ℕ, 10 ≤ (H:ℝ)/p →
    (∀ j ∈ B, base X p ≤ origin H p j ∧ origin H p j < 16*base X p ∧
      ∃ T ∈ L, mismatch T sign (origin H p j) (span H p)) →
        (B.card:ℝ) ≤ α/4*size X H

def fraction (α : ℝ) (k : ℕ) := (α/1000)^2/(16*(k:ℝ))^2/2

structure Stage (M : Model P Γ) (W : Set (Phase G)) (q : ℕ)
    (η ε τ : ℝ) (X H : ℕ) (p : ℝ) (S Q : Finset ℕ) where
  hp : 0 < H
  T : Finset ℕ
  sub : T ⊆ S
  spaced : Spaced X H T
  w : ℕ → Phase G
  adm : ∀ x ∈ T, w x ∈ W
  corr : ∀ x ∈ T, ∃ y, reads q x (w x) y ∧ η*H ≤ |localSum H x y|
  graph : Built M ε X H p w T Q
  density : τ*height X H*((Q.card:ℝ)^2) ≤ graph.D.edges.card

def Guard (M : Model P Γ) (W : Set (Phase G)) (U : Scales) (φ : ℕ → ℕ)
    (S : ℕ → Finset ℕ) (q : ℕ) (η : ℝ) :=
  ∀ a : Fin M.h → ℤ, a ≠ 0 → ∀ (b : ℕ) (C : ℝ), ∀ᶠ i in atTop,
    ∀ x ∈ S i, ∀ g ∈ W, ∀ y, reads q x g y →
      η*U.H (φ i) ≤ |localSum (U.H (φ i)) x y| → Free M g.path x (U.H (φ i)) a b C

end
end Liouville.Launch
