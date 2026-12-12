import Liouville.RigidCornerGeometry

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

open Closure
variable {x y t v : ℝ} {s q : ℕ} {E F U : ℝ → G} {a e f : Point}

/-- The two layers are coordinate projections, allowing redundant chart coordinates. -/
structure Projection (R : Layer Γ h z) (coord : G → Fin k → ℝ) where
  hor : Fin h → Fin k
  ver : Fin z → Fin k
  horizontal : ∀ a i, R.hor a i = coord a (hor i)
  vertical : ∀ a j, R.ver a j = coord a (ver j)

theorem Projection.small (π : Projection R coord) (atlas : Atlas X coord N) (hd : N ≤ d)
    (hs : 0 < s) (hl : 0 < L) (hu : U ∈ P)
    (hb : ∀ t, (s:ℝ)*t ∈ window x L → box coord B (U t)) :
    R.Small d s B (L*x) L U := by
  apply Layer.Control.small hs hl
  refine ⟨fun i => ?_,fun j => ?_,fun t ht => ?_⟩
  · obtain ⟨p,hp,he⟩ := atlas.poly _ hu (π.hor i)
    exact ⟨p,hp.trans hd,fun t => (π.horizontal _ i).trans (he t)⟩
  · obtain ⟨p,hp,he⟩ := atlas.poly _ hu (π.ver j)
    exact ⟨p,hp.trans hd,fun t => (π.vertical _ j).trans (he t)⟩
  simp only [π.horizontal,π.vertical]
  exact ⟨fun i => hb t ht _,fun j => hb t ht _⟩

theorem Trajectory.polynomial (atlas : Atlas X coord N) (ha : Trajectory X Q coord N b p L C a e E) :
    E ∈ P :=
  atlas.error (mem_product.mp ha.1).1 (mem_product.mp ha.2.1).1 ha.2.2.2.2

theorem scale_mem (atlas : Atlas X coord N) (he : E ∈ P) (hs : 0 < s) :
    scale (s:ℝ) E ∈ P :=
  atlas.sys.closed _ he _ (by positivity)

/-- Pointwise coordinate bounds suffice for the two noncommutative products. -/
structure CornerChart (coord : G → Fin k → ℝ) (b : ℝ) (B : ℕ) : Prop where
  triangle : ∀ a e f, box coord b a → box coord b e → box coord b f →
    box coord B (a*f*e⁻¹)
  square : ∀ a e f g, box coord b a → box coord b e → box coord b f → box coord b g →
    box coord B (a*f*e⁻¹*g⁻¹)

end
end Liouville.Tower.Priming
