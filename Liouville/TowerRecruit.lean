import Liouville.TowerDiscard
import Liouville.ReplicateSchedule
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {X : State D P Γ} {u : ℕ}
open ClusterPack Replicate
variable {n m : ℕ} {Pr : Finset ℕ}

namespace Schedule
variable (A : Schedule X Pr J u n m)

variable {C k d : ℕ}

def Fit (A : Schedule X Pr J u n m) (E : Finset (V × ℕ)) :=
  ∀ r ∈ Pr, ∃ F : Fans X r u, ∀ x ∈ X.A.verts, (x,r) ∉ E → A.pool r x ⊆ F.pool x

def Allowed (_A : Schedule X Pr J u n m) (E : Finset (V × ℕ)) (C k a d : ℕ) :=
  ∀ U ⊆ Pr, Pr.card ≤ d*U.card → ∀ z : ℕ,
    n*m^2*U.card*z ≤ 2*budget U J X.A.verts Pr m C k n (removed X E) →
    a*z ≤ X.A.verts.card*Pr.card^2

theorem absorb_loss (ha : 0 < a) (hδ : 16 ≤ a*τ*β)
    (hρ : ρ ≤ τ/16 * (β*X.A.verts.card) * (Pr.card:ℝ)^2)
    {z : ℕ} (hz : a*z ≤ X.A.verts.card*Pr.card^2) :
    ρ + (z:ℝ) ≤ τ/8*(β*X.A.verts.card)*(Pr.card:ℝ)^2 := by
  have h : (a:ℝ)*z ≤ X.A.verts.card*(Pr.card:ℝ)^2 := by exact_mod_cast hz
  have hb : (z:ℝ) ≤ τ/16*(β*X.A.verts.card)*(Pr.card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ) by positivity)
    linarith only [h,mul_le_mul_of_nonneg_right hδ
      (show 0 ≤ X.A.verts.card*(Pr.card:ℝ)^2 by positivity)]
  linarith only [hb,hρ]

theorem recruit (H : A.Laws C k) (hm : 2*k ≤ m)
    (ha : 0 < a) (hδ : 16 ≤ a*τ*β)
    (hρ : ρ ≤ τ/16 * (β*X.A.verts.card) * (Pr.card:ℝ)^2)
    (hn : 0 < Pr.card) (hl : ∀ r ∈ Pr, L ≤ r)
    (E : Finset (V × ℕ)) (hf : A.Fit E) (hb : A.Allowed E C k a d)
    (hs : ∃ U ⊆ Pr, Pr.card ≤ d*U.card ∧
      ∀ r ∈ U, β*X.A.verts.card ≤ ((A.starts E r).card:ℝ)) :
    Passage X L J β ρ τ ((Pr.card:ℝ)^2) := by
  obtain ⟨U,hu,hd,hs⟩ := hs
  have hp : U.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hd
    omega)
  obtain ⟨r,hr,Q,hQ,hrev,he,hc,hp⟩ := A.propagate H hp hu hm (removed X E)
  obtain ⟨F,hF⟩ := hf r (hu hr)
  exact A.passage F E Q hF hrev (fun i hi h =>
    he i hi (mem_filter.mpr ⟨hQ hi,h⟩)) hp (hl r (hu hr)) (hs r hr)
    (absorb_loss ha hδ hρ (hb U hu hd _ hc))
end Schedule
end
end Liouville.Tower
