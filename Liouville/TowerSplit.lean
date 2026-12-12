import Liouville.TowerFrontier
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {A : Part D} (U : Layers A J)

namespace Layers
omit [Group G]
theorem separate (i : ℕ) (hτ : 0 < τ) (hd : τ ≤ A.density W)
    (hw : 0 < W) (hm : 0 < β*A.verts.card)
    (hl : β*A.verts.card ≤ (U.front i).verts.card)
    (hr : β*A.verts.card ≤ (U.back i).verts.card)
    (ha : (A.links.card:ℝ) ≤ (U.front i).links.card + ((U.back i).links.card:ℝ) +
      τ/8 * min ((U.front i).verts.card:ℝ) ((U.back i).verts.card:ℝ) * W +
      τ/8 * (β*A.verts.card) * W) : ∃ B C : Part D, Cut A B C W := by
  have hx := le_min hl hr
  have ht : τ/8 * (β*A.verts.card) * W ≤
      τ/8 * min ((U.front i).verts.card:ℝ) ((U.back i).verts.card:ℝ) * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hw.le
  have hs := U.sizes i
  rcases le_total (U.front i).verts.card (U.back i).verts.card with h|h
  · refine ⟨U.front i,U.back i,card_pos.mp (Nat.cast_pos.mp (hm.trans_le hl)),h,hs,
      U.inside _,sdiff_subset,filter_subset _ _,filter_subset _ _,?_⟩
    rw [min_eq_left (Nat.cast_le.mpr h)] at ha ht
    linarith only [ha,ht,mul_le_mul_of_nonneg_right hd
      (show 0 ≤ ((U.front i).verts.card:ℝ)*W by positivity)]
  refine ⟨U.back i,U.front i,card_pos.mp (Nat.cast_pos.mp (hm.trans_le hr)),h,
    hs.trans (Nat.add_comm _ _),sdiff_subset,U.inside _,filter_subset _ _,filter_subset _ _,?_⟩
  rw [min_eq_right (Nat.cast_le.mpr h)] at ha ht
  linarith only [ha,ht,mul_le_mul_of_nonneg_right hd
    (show 0 ≤ ((U.back i).verts.card:ℝ)*W by positivity)]

theorem count_upper (h : Growth D Y W K τ ρ)
    (hy : 0 < Y) (hw : 0 < W) (hk : 0 < K) (ht : τ ≤ K) (B : Part D) :
    (B.links.card:ℝ) ≤ 3*K*B.verts.card*W := by
  rcases B.verts.eq_empty_or_nonempty with he|he
  · have hb : B.links = ∅ := eq_empty_iff_forall_notMem.mpr fun e he' =>
      notMem_empty _ (he ▸ (B.endpoints e he').1)
    simp [hb,he]
  have hu : B.mass Y ≤ 2 := (div_le_iff₀ hy).mpr
    ((Nat.cast_le.mpr (card_le_card B.vsub)).trans h.size)
  have hv : B.density W ≤ 3*K := by
    linarith [h.inner B,mul_le_mul_of_nonneg_left hu hk.le]
  rw [Part.count he hw,mul_assoc (3*K)]
  exact mul_le_mul_of_nonneg_right hv (by positivity)
end Layers
end
end Liouville.Tower
