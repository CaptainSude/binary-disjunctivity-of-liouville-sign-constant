import Liouville.TowerSplit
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
theorem absorb (i : ℕ) (h : Growth D Y W K τ ρ)
    (hy : 0 < Y) (hw : 0 < W) (hk : 0 < K) (ht : τ ≤ K) (hτ : 0 < τ)
    (hd : τ ≤ A.density W) (he : 0 < ξ) (hξ : ξ ≤ 1) (hb : 4*K*β ≤ ξ*τ)
    (hm : 0 < β*A.verts.card) (hl : β*A.verts.card ≤ (U.front i).verts.card)
    (hr : ((U.back i).verts.card:ℝ) ≤ β*A.verts.card)
    (ha : (A.links.card:ℝ) ≤ (U.front i).links.card + ((U.back i).links.card:ℝ) +
      τ/8 * min ((U.front i).verts.card:ℝ) ((U.back i).verts.card:ℝ) * W +
      τ/8 * (β*A.verts.card) * W) : (1-ξ)*A.density W ≤ (U.front i).density W := by
  have hm' := card_pos.mp (Nat.cast_pos.mp (hm.trans_le hl))
  have hv : (U.front i).verts ⊆ A.verts := U.inside _
  have hn := hm'.mono hv
  have hc := count_upper h hy hw hk ht (U.back i)
  have hd' : A.links.card ≤ ((U.front i).links.card:ℝ) + ξ*A.density W * A.verts.card * W := by
    rw [min_eq_right (hr.trans hl)] at ha
    have hh := mul_le_mul_of_nonneg_right hr (show 0 ≤ 3*K*W + τ/8*W by positivity)
    have ht' := mul_le_mul_of_nonneg_right ht (mul_nonneg hm.le hw.le)
    have hf := mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hd he.le))
      (show 0 ≤ (A.verts.card:ℝ)*W by positivity)
    linarith only [ha,hc,hh,ht',hf,mul_nonneg hk.le (mul_nonneg hm.le hw.le)]
  rw [Part.count hn hw,Part.count hm' hw] at hd'
  have hp : 0 ≤ (1-ξ)*A.density W := mul_nonneg (sub_nonneg.mpr hξ) (hτ.le.trans hd)
  apply le_of_mul_le_mul_right _ (show 0 < ((U.front i).verts.card:ℝ)*W by
    have := card_pos.mpr hm'; positivity)
  have he' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hv)) hw.le) hp
  linarith only [hd',he']
end Layers
end
end Liouville.Tower
