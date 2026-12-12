import Liouville.SpectrumSlide
import Mathlib.Analysis.Fourier.AddCircle
namespace Liouville.Spectrum
open MeasureTheory Collision
noncomputable section

theorem set_shift {G : Type} [MeasurableSpace G] [AddGroup G] [MeasurableAdd G]
    {μ : Measure G} [μ.IsAddRightInvariant] {U : Set G} (hu : MeasurableSet U)
    (h : G) (f : G → ℂ) :
    ∫ t in slide U h, f (t+h) ∂μ = ∫ t in U, f t ∂μ := by
  have hs : MeasurableSet (slide U h) := hu.preimage (measurable_id.add_const h)
  rw [← integral_indicator hs,← integral_indicator hu,← integral_add_right_eq_self (U.indicator f) h]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t+h ∈ U
  · rw [Set.indicator_of_mem (show t ∈ slide U h from ht),Set.indicator_of_mem ht]
  rw [Set.indicator_of_notMem (show t ∉ slide U h from ht),Set.indicator_of_notMem ht]

theorem diff_integral {U V : Set ℝ} (hu : IsCompact U) (hv : IsCompact V)
    (he : volume.real U = volume.real V) {f : ℝ → ℂ} (hf : Continuous f)
    (hn : ∀ t, ‖f t‖ ≤ 1) :
    ‖(∫ t in U, f t) - ∫ t in V, f t‖ ≤ 2*volume.real (U \ V) := by
  have ht := (hu.inter_right hv.isClosed).measurableSet
  have hb (s : Set ℝ) (hc : IsCompact s) (hs : U ∩ V ⊆ s) :
      ‖(∫ t in s, f t) - ∫ t in U ∩ V, f t‖ ≤ volume.real s - volume.real (U ∩ V) := by
    rw [← integral_diff ht (hf.continuousOn.integrableOn_compact hc) hs,
      ← measureReal_diff hs ht hc.measure_lt_top.ne]
    simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const
      (measure_lt_top_mono Set.diff_subset hc.measure_lt_top)
      (fun t (_ : t ∈ s \ (U ∩ V)) => hn t)
  have ha := hb U hu Set.inter_subset_left
  have hd := hb V hv Set.inter_subset_right
  rw [← he] at hd
  have hm : U \ V = U \ (U ∩ V) := by ext; simp only [Set.mem_diff,Set.mem_inter_iff]; tauto
  rw [hm,measureReal_diff Set.inter_subset_left ht hu.measure_lt_top.ne]
  have hz := (norm_sub_le _ _).trans (add_le_add ha hd)
  rw [sub_sub_sub_cancel_right] at hz
  linarith

theorem cancel {U : Set ℝ} {Y : ℝ} {D : ℕ} (hu : SimpleSet Y D U)
    {f : ℝ → ℂ} (hf : Continuous f) (hn : ∀ t, ‖f t‖ ≤ 1) {h : ℝ}
    (hs : ∀ t, f (t+h) = -f t) :
    ‖∫ t in U, f t‖ ≤ Y^D * |h| := by
  have hc := compact_simple hu
  have he : volume.real (slide U h) = volume.real U :=
    (measurePreserving_add_right volume h).measureReal_preimage hc.measurableSet.nullMeasurableSet
  have hd := diff_integral hc (slide_compact hc h) he.symm hf hn
  have ht := set_shift (μ := volume) hc.measurableSet h f
  simp only [hs,integral_neg] at ht
  rw [neg_eq_iff_eq_neg] at ht
  rw [ht,sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hd
  linarith only [hd,lost_length hu h]

end
end Liouville.Spectrum
