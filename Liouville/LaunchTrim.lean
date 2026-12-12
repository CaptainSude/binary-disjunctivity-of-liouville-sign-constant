import Liouville.LaunchBase
namespace Liouville.Launch
open Finset Sliding
noncomputable section
open scoped Classical

variable {S : Finset ℕ} {η δ : ℝ}

/-- After removing the first site, disjoint intervals of width 100H fit
inside a single translate of the original interval. -/
private theorem card_erase_min {X H : ℕ} (hs : Spaced X H S) (hH : 0 < H)
    (hne : S.Nonempty) :
    ((S.erase (S.min' hne)).card : ℝ) ≤ size X H := by
  let a := S.min' hne
  have ha : a ∈ S := S.min'_mem hne
  have hx := (mem_Ico.mp (hs.inside ha)).1
  have h : ((S.erase a) ×ˢ range (100 * H)).card ≤
      (Ico (X + 100 * H) (X + X + 100 * H)).card := by
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1 + z.2)
    · rintro ⟨x, j⟩ hz
      obtain ⟨hx', hj⟩ := mem_product.mp hz
      obtain ⟨hxa, hxs⟩ := mem_erase.mp hx'
      have hax := hs.apart a ha x hxs (lt_of_le_of_ne (S.min'_le x hxs) (Ne.symm hxa))
      have hxx := (mem_Ico.mp (hs.inside hxs)).2
      have hj' := mem_range.mp hj
      change x + j ∈ Ico _ _
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · rintro ⟨x, i⟩ hx' ⟨y, j⟩ hy' he
      obtain ⟨hx, hi⟩ := mem_product.mp hx'
      obtain ⟨hy, hj⟩ := mem_product.mp hy'
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have hxS := (mem_erase.mp hx).2
      have hyS := (mem_erase.mp hy).2
      change x + i = y + j at he
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · have := hs.apart x hxS y hyS hxy
        omega
      · exact Prod.ext hxy (show i = j by omega)
      · have := hs.apart y hyS x hxS hxy
        omega
  rw [card_product, card_range, Nat.card_Ico] at h
  have hc : (S.erase a).card * (100 * H) ≤ X := by omega
  unfold size site length
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hc

/-- A dense family of selected pairs persists when the first site is discarded. -/
theorem trim (D : Sieve.Packet S η) (hδ : 0 < δ) (hm : δ*D.X < (S.card:ℝ)*D.H)
    (hy : 1 ≤ η*δ*size D.X D.H) :
    ∃ T ⊆ S, (T.card:ℝ) ≤ size D.X D.H ∧ ∃ E ⊆ D.selected, E ⊆ T ×ˢ D.chosen ∧
      η*δ*size D.X D.H*D.chosen.card ≤ (E.card:ℝ) := by
  have hH := D.pos
  have hx := hH.trans_le D.short
  have hne : S.Nonempty := by
    by_contra he
    rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he), Nat.cast_zero, zero_mul] at hm
    exact (not_lt_of_ge (by positivity)) hm
  let a := S.min' hne
  let T := S.erase a
  let E := D.selected.filter fun z => z.1 ∈ T
  have hpair : D.selected ⊆ S ×ˢ D.chosen := filter_subset _ _
  refine ⟨T, erase_subset a S, card_erase_min D.space hH hne, E, filter_subset _ _, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz', ht⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨ht, (mem_product.mp (hpair hz')).2⟩
  have hsub : D.selected ⊆ E ∪ ({a} ×ˢ D.chosen) := by
    intro z hz
    obtain ⟨hs, hq⟩ := mem_product.mp (hpair hz)
    by_cases he : z.1 = a
    · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr he, hq⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, mem_erase.mpr ⟨he, hs⟩⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product,card_singleton,one_mul] at hc
  have hu : (D.selected.card : ℝ) ≤ E.card + (D.chosen.card : ℝ) := by exact_mod_cast hc
  have hsmall : 100*δ*size D.X D.H < (S.card:ℝ) := by
    unfold size site length
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith only [hm]
  have hbound : η*δ*size D.X D.H + 1 ≤ η/16*S.card := by
    linarith only [hy, mul_lt_mul_of_pos_left hsmall D.threshold]
  linarith only [D.selected_size, hu,
    mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (α := ℝ) D.chosen.card)]

end
end Liouville.Launch
