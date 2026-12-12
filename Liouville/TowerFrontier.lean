import Liouville.TowerLeak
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
theorem frontier {i : ℕ} (hi : i+2 ≤ 2*J)
    (h : Growth D Y W K τ ρ) (hy : 0 < Y) (hw : 0 < W) (hk : 0 < K)
    (hu : K*((U.R (i+2)).card - ((U.R i).card:ℝ)) ≤ τ*Y/8) :
    (A.links.card:ℝ) ≤ (U.front i).links.card + ((U.back i).links.card:ℝ) +
      τ/8 * min ((U.front i).verts.card:ℝ) ((U.back i).verts.card:ℝ) * W +
      (ρ + ((A.links \ U.Q).card:ℝ)) := by
  let L := U.left i
  let R := U.right i
  have hf : L ⊆ (U.front i).verts := sdiff_subset
  have hb : R ⊆ (U.back i).verts := sdiff_subset_sdiff (U.inside _) Subset.rfl
  have hc := h.cross L R (hf.trans (U.front i).vsub) (hb.trans (U.back i).vsub)
  have hs : (L.card:ℝ) + R.card = (U.R (i+2)).card - ((U.R i).card:ℝ) := by
    unfold L R left right
    have h₁ := U.nested (show i ≤ i+1 by omega)
    have h₂ := U.nested (show i+1 ≤ i+2 by omega)
    rw [card_sdiff_of_subset h₁,card_sdiff_of_subset h₂,
      Nat.cast_sub (card_le_card h₁),Nat.cast_sub (card_le_card h₂)]
    ring
  rw [← hs] at hu
  have ha : K*L.card*R.card*W/Y ≤
      τ/8 * min ((U.front i).verts.card:ℝ) ((U.back i).verts.card:ℝ) * W := by
    rw [div_le_iff₀ hy]
    rcases le_total ((U.front i).verts.card:ℝ) ((U.back i).verts.card:ℝ) with ha|ha
    · rw [min_eq_left ha]
      have ht : K*R.card ≤ τ*Y/8 := by linarith [show 0 ≤ K*L.card by positivity]
      have hf' := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hf)
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul ht hf' (by positivity)
        ((by positivity : 0 ≤ K*R.card).trans ht)) hw.le]
    rw [min_eq_right ha]
    have ht : K*L.card ≤ τ*Y/8 := by linarith [show 0 ≤ K*R.card by positivity]
    have hb' := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hb)
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul ht hb' (by positivity)
      ((by positivity : 0 ≤ K*L.card).trans ht)) hw.le]
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (U.leak hi)
  simp only [Nat.cast_add] at hl
  linarith only [hl,hc,ha]

end Layers
end
end Liouville.Tower
