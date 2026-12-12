import Liouville.TowerTrace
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

/-- Coordinate data at the end of the tower. It suffices to specify the
colors and overlaps on a fixed proportion of the lifted edges. -/
def Paint (M : ℕ → Mesh) :=
  Tendsto (fun i => (M i).Y) atTop atTop ∧ Tendsto (fun i => (M i).mesh) atTop (𝓝 0) ∧
  ∃ B b D C w : ℕ, 0 < D ∧ 0 < w ∧ ∀ᶠ i in atTop,
    (M i).Y ≤ (A.input i).Y ∧ Graph.Fine (M i) B ∧ Graph.Active (M i) ∧
    CompatibleColors (M i) b D C ∧
    ∃ H : Graph (M i), H.Colored ∧ A.Trace Z i w H ∧
      ∀ v ∈ (M i).pairs, (M i).overlap v = H.avg v

theorem massive {M : ℕ → Mesh} (h : A.Paint Z M) : Graph.Massive M := by
  obtain ⟨hy,hm,B,b,D,C,w,hD,hw,hp⟩ := h
  obtain ⟨δ,hδ,hd⟩ := A.density
  refine ⟨hy,hm,B,b,D,C,δ/w,_,_,hD,by positivity,
    A.band_shrink hy (hp.mono fun _ hi => hi.1),?_⟩
  filter_upwards [hp,hd] with i hi hd'
  obtain ⟨hY,hf,ha,hc,H,hg,ht,ho⟩ := hi
  exact ⟨hf,ha,hc,H,hg,A.trace_density Z ht hw hδ hY hd',ho,ht.1,ht.2.1⟩

theorem supplied {M : ℕ → Mesh} (h : A.Paint Z M) (ht : Spectrum.PrimeTwists) :
    Graph.Supplied M :=
  (A.massive Z h).supplied ht
end Series
end
end Liouville.Tower
