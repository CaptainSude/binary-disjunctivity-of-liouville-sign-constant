import Liouville.TowerFinish
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}

omit [Group G] in
theorem Part.count {A : Part D} (h : A.verts.Nonempty) (hw : 0 < W) :
    (A.links.card:ℝ) = A.density W * (A.verts.card * W) := by
  have hp := card_pos.mpr h
  exact (div_mul_cancel₀ _ (by positivity : (A.verts.card:ℝ)*W ≠ 0)).symm

structure Cut (A B C : Part D) (W : ℝ) : Prop where
  small : B.verts.Nonempty
  order : B.verts.card ≤ C.verts.card
  cover : A.verts.card = B.verts.card + C.verts.card
  left : B.verts ⊆ A.verts
  right : C.verts ⊆ A.verts
  left_links : B.links ⊆ A.links
  right_links : C.links ⊆ A.links
  loss : (A.links.card:ℝ) ≤ B.links.card + (C.links.card:ℝ) +
    A.density W * B.verts.card * W/4

theorem Cut.move {X : State D P Γ} {B C : Part D} (h : Cut X.A B C W) (hw : 0 < W) :
    Move X L ξ W := by
  have hn := card_pos.mpr h.small
  have ha := h.order
  have hc := h.cover
  by_cases hd : X.A.density W ≤ C.density W
  · exact ⟨C,h.right,h.right_links,Or.inr ⟨by omega,Or.inl hd⟩⟩
  refine ⟨B,h.left,h.left_links,Or.inr ⟨by omega,Or.inr ⟨by omega,?_⟩⟩⟩
  have hC := hn.trans_le ha
  have hh := h.loss
  rw [Part.count (card_pos.mp (show 0 < X.A.verts.card by omega)) hw,
    Part.count h.small hw,Part.count (card_pos.mp hC) hw,hc,Nat.cast_add] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (B.verts.card:ℝ)*W)
  linarith only [hh,mul_le_mul_of_nonneg_right (le_of_not_ge hd)
    (show 0 ≤ (C.verts.card:ℝ)*W by positivity)]

def Alternative (X : State D P Γ) (L : ℕ) (ξ W : ℝ) :=
  (∃ B : Part D, B.verts ⊆ X.A.verts ∧ B.links ⊆ X.A.links ∧
    ∃ r ≥ L, Ready X B r ∧ (1-ξ)*X.A.density W ≤ B.density W) ∨
  ∃ B C : Part D, Cut X.A B C W

theorem Alternative.move {X : State D P Γ} (h : Alternative X L ξ W) (hw : 0 < W) :
    Move X L ξ W := by
  rcases h with ⟨B,hb,hs,hl⟩|⟨B,C,hc⟩
  · exact ⟨B,hb,hs,Or.inl hl⟩
  exact hc.move hw
end
end Liouville.Tower
