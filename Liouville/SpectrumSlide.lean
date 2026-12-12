import Liouville.SpectrumBound
namespace Liouville.Spectrum
open Finset MeasureTheory Collision
noncomputable section

def slide {G : Type} [Add G] (U : Set G) (h : G) := {t | t+h ∈ U}

variable {U : Set ℝ} {Y : ℝ} {D : ℕ}

theorem compact_simple (hu : SimpleSet Y D U) : IsCompact U := by
  obtain ⟨_,I,a,b,_,rfl⟩ := hu
  exact I.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)

theorem slide_compact {G : Type} [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G]
    {s : Set G} (hs : IsCompact s) (h : G) : IsCompact (slide s h) := by
  have he : slide s h = (fun t => t-h) '' s := by
    ext t
    constructor
    · exact fun ht => ⟨t+h,ht,add_sub_cancel_right _ _⟩
    rintro ⟨u,hu,rfl⟩
    change u-h+h ∈ s
    simpa
  rw [he]
  exact hs.image (continuous_id.sub continuous_const)

theorem lost_length (hu : SimpleSet Y D U) (h : ℝ) :
    volume.real (U \ slide U h) ≤ Y^D * |h| := by
  obtain ⟨_,I,a,b,hI,hU⟩ := hu
  let left := fun i => if 0 ≤ h then b i-h else a i
  let strip := fun i => Set.Icc (left i) (left i+|h|)
  have hs : U \ slide U h ⊆ ⋃ i ∈ I, strip i := by
    intro t ht
    obtain ⟨ht,hh⟩ := ht
    change t+h ∉ U at hh
    rw [hU] at ht hh
    obtain ⟨i,hi,ha,hb⟩ := Set.mem_iUnion₂.mp ht
    have hn : ¬ (a i ≤ t+h ∧ t+h ≤ b i) := fun hg => hh (Set.mem_iUnion₂.mpr ⟨i,hi,hg⟩)
    refine Set.mem_iUnion₂.mpr ⟨i,hi,?_⟩
    unfold strip left
    split
    next hp =>
      rw [abs_of_nonneg hp]
      have he : ¬ t+h ≤ b i := fun he => hn ⟨by linarith,he⟩
      constructor <;> linarith
    next hp =>
      rw [abs_of_neg (lt_of_not_ge hp)]
      have he : ¬ a i ≤ t+h := fun he => hn ⟨he,by linarith⟩
      constructor <;> linarith
  have hc : IsCompact (⋃ i ∈ I, strip i) :=
    I.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)
  apply (measureReal_mono hs hc.measure_lt_top.ne).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  have he (i) : volume.real (strip i) = |h| := by
    unfold strip
    rw [Real.volume_real_Icc_of_le (by linarith [abs_nonneg h])]
    ring
  simp only [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hI (abs_nonneg h)

end
end Liouville.Spectrum
