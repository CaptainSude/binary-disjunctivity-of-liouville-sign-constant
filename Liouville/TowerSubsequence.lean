import Liouville.TowerPaint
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

open Filter Topology Collision
namespace Series
variable (A : Series I P Γ) (Z : A.Result) {w : ℕ}

def along (ψ : ℕ → ℕ) (ht : Tendsto ψ atTop atTop) : Series I P Γ where
  D := fun i => A.D (ψ i)
  input := fun i => A.input (ψ i)
  unique i := A.unique (ψ i)
  density := by
    obtain ⟨δ,hδ,hd⟩ := A.density
    exact ⟨δ,hδ,ht.eventually hd⟩
  grows := A.grows.comp ht
  bands := ⟨A.bands.1.comp ht,fun d => ht.eventually (A.bands.2.1 d),ht.eventually A.bands.2.2⟩
  length s := ht.eventually (A.length s)

def sample (ψ : ℕ → ℕ) (ht : Tendsto ψ atTop atTop) : (A.along ψ ht).Result :=
  fun i => Z (ψ i)

def Realized (U : Sliding.Scales) (φ : ℕ → ℕ) :=
  ∃ (ψ : ℕ → ℕ) (ht : Tendsto ψ atTop atTop) (M : ℕ → Mesh),
    (A.along ψ ht).Paint (A.sample Z ψ ht) M ∧
    (Nonabelian M ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields M b n K),
      Abelian.Realization D U φ)

theorem graph {U : Sliding.Scales} {φ : ℕ → ℕ}
    (h : ∀ Z : A.Result, A.Fine Z → A.Realized Z U φ) (hp : Spectrum.PrimeTwists) :
    ∃ M : ℕ → Mesh, Graph.Supplied M ∧
      (Nonabelian M ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields M b n K),
        Abelian.Realization D U φ) := by
  obtain ⟨Z⟩ := A.lift
  obtain ⟨ψ,ht,M,hm,hg⟩ := h Z (A.fine Z)
  exact ⟨M,(A.along ψ ht).supplied (A.sample Z ψ ht) hm hp,hg⟩
end Series
end
end Liouville.Tower
