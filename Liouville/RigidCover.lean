import Liouville.RigidBand
namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

variable {ρ b₁ b₂ b₃ : ℝ} {t l : ℕ}

theorem ball_bound (geo : Window X.A.verts Q p Y) (hc : C ≤ H*p)
    (x : Point) (hx : x ∈ X.A.verts ×ˢ Q) :
    (ball (X.A.verts ×ˢ Q) (Closure.rel X Q coord N b p L C) x).card ≤
      Q.card * (2*(2*H)+1) := by
  apply geo.ball_size _ x hx
  intro y _ z _ hw
  rw [location,location,← sub_div,abs_div,abs_of_pos geo.positive,div_le_iff₀ geo.positive]
  exact hw.2.2.1.trans hc

theorem terminal (A₀ : Schedule X Q J u n m)
    (ht : Tests R (fun x => L*x) L d B Q D bad)
    (hQ : ∀ i ∈ X.A.links, D.q i ∈ Q) (he : X.A.links ⊆ (clean D bad).links)
    (hp : ∀ p ∈ Q, Nat.Prime p) (hu : (2*K+1)*(2*H+1) < u)
    (hb : ∀ v, (bad v).card ≤ K) (geo : Window X.A.verts Q p Y)
    (hC : 0 ≤ C) (bound : 8*C ≤ H*p)
    (hZ : ∀ x y, A₀.Z x y → Closure.rel X Q coord N b p L C x y)
    (hr₁ : Closure.Ready X Q coord N ρ b₁ p L l)
    (hr₂ : Closure.Ready X Q coord N ρ b₂ p L l)
    (hr₃ : Closure.Ready X Q coord N ρ b₃ p L l)
    (hw₁ : Closure.ViaBounds X Q coord N b b₁ p L C)
    (hw₂ : Closure.ViaBounds X Q coord N b₁ b₂ p L (2*C))
    (hw₃ : Closure.ViaBounds X Q coord N b₂ b₃ p L (2*(2*C)))
    (hc : Corners X Q coord N b₃ p L (2*(2*(2*C))) R d B)
    (size : l*(2*H+1) < t) (small : t ≤ u)
    (room : 2*t*(Q.card*(2*(2*H)+1)) ≤ u^2) :
    Nonempty (A₀.Terminal t t t (Q.card*(2*(2*H)+1))) := by
  have s₁ : C ≤ H*p := by linarith
  have s₂ : 2*C ≤ H*p := by linarith
  have s₃ : 2*(2*C) ≤ H*p := by linarith
  have s₄ : 2*(2*(2*C)) ≤ H*p := by linarith
  refine ⟨⟨_,_,_,by omega,small,small,room,?_,
    Closure.restricted_closure geo hr₂ s₂ size hw₂,
    Closure.restricted_closure geo hr₃ s₃ size hw₃,
    ball_bound geo s₃,realize_rel A₀ ht hQ he hp hu hb geo s₄ hc⟩⟩
  intro x y F hF hn
  exact Closure.restricted_closure geo hr₁ s₁ size hw₁ x y F hF
    (fun z hz => ⟨hZ _ _ (hn z hz).1,hZ _ _ (hn z hz).2⟩)

end
end Liouville.Tower.Priming
