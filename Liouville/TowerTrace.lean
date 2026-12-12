import Liouville.TowerSeries
import Liouville.ShiftMass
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

/-- A positive fraction of the surviving edges is still represented
after coefficient removal. The labels are indices of the original sites. -/
def Trace (i w : ℕ) {M : Mesh} (H : Graph M) :=
  H.band = (A.input i).Pr ∧ H.P = (A.input i).p ∧
  ∃ (R : Finset I) (label : ℝ → ℕ), R ⊆ (Z i).retained ∧
    (Z i).retained.card ≤ w*R.card ∧
    Set.InjOn label (A.D i).vertices ∧
    ∀ e ∈ R, ((A.D i).p e,(A.D i).q e) ∈ H.band ×ˢ H.band ∧
      (label ((A.D i).src e),label ((A.D i).dst e)) ∈ H.edges ((A.D i).p e,(A.D i).q e)

theorem trace_count {i : ℕ} {M : Mesh} {H : Graph M} (h : A.Trace Z i w H) :
    ((Z i).retained.card:ℝ) ≤ w*H.totalEdges := by
  obtain ⟨_,_,R,f,hR,hc,hf,he⟩ := h
  have h₁ : R.card ≤ ((H.band ×ˢ H.band).sigma H.edges).card := by
    let D := A.D i
    apply card_le_card_of_injOn (fun e => ⟨(D.p e,D.q e),(f (D.src e),f (D.dst e))⟩)
    · exact fun e h => mem_sigma.mpr (he e h)
    intro e h f' h' heq
    have h₀ := (Z i).original (hR h)
    have h₁ := (Z i).original (hR h')
    have hp := Prod.mk.inj (congrArg Sigma.fst heq)
    have hx := Prod.mk.inj (congrArg (fun v : (Σ _ : ℕ × ℕ, ℕ × ℕ) => v.2) heq)
    exact A.unique i _ h₀ _ h₁
      (hf (D.inside _ h₀).1 (D.inside _ h₁).1 hx.1)
      (hf (D.inside _ h₀).2 (D.inside _ h₁).2 hx.2) hp.1 hp.2
  rw [card_sigma] at h₁
  unfold Graph.totalEdges
  exact_mod_cast hc.trans (Nat.mul_le_mul_left w h₁)

theorem trace_density {δ : ℝ} {i : ℕ} {M : Mesh} {H : Graph M}
    (h : A.Trace Z i w H) (hw : 0 < w) (hp : 0 < δ)
    (hy : M.Y ≤ (A.input i).Y) (hd : δ ≤ (A.input i).τ^2/(2*(A.input i).K)) :
    δ/w*M.Y*(H.band.card:ℝ)^2 ≤ H.totalEdges := by
  rw [h.1,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm H.totalEdges]
  apply le_trans _ (A.trace_count Z h)
  apply le_trans _ (Z i).count
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hd hy M.positive.le (hp.le.trans hd)) (sq_nonneg _)
end Series
end
end Liouville.Tower
