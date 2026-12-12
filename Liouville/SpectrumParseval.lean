import Liouville.SpectrumProject
import Liouville.SpectrumBound
namespace Liouville.Spectrum
open MeasureTheory Collision AddCircle
open scoped ComplexConjugate
noncomputable section
variable {T : ℝ} [hT : Fact (0 < T)]

variable {U V : Set (AddCircle T)}

def coeff (U : Set (AddCircle T)) (k : ℤ) := ∫ x in U, fourier (-k) x ∂haarAddCircle

def ind (hu : MeasurableSet U) := indicatorConstLp (μ := haarAddCircle) 2 hu
  (measure_ne_top _ _) (1:ℂ)

theorem ind_ae (hu : MeasurableSet U) :
    ⇑(ind hu) =ᵐ[haarAddCircle] U.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn

theorem ind_coeff (hu : MeasurableSet U) (k : ℤ) :
    inner ℂ (fourierBasis k) (ind hu) = coeff U k := by
  rw [← HilbertBasis.repr_apply_apply,fourierBasis_repr,fourierCoeff,coeff,← integral_indicator hu]
  apply integral_congr_ae
  filter_upwards [ind_ae hu] with x hx
  by_cases ht : x ∈ U <;> simp [hx,Set.indicator,ht]

theorem ind_inner (hu : MeasurableSet U) (hv : MeasurableSet V) :
    inner ℂ (ind hu) (ind hv) = (haarAddCircle.real (U ∩ V) : ℂ) := by
  have he : (∫ _ in U ∩ V, (1:ℂ) ∂haarAddCircle) = (haarAddCircle.real (U ∩ V) : ℂ) := by
    rw [setIntegral_const,Complex.real_smul,mul_one]
  rw [L2.inner_def,← he,← integral_indicator (hu.inter hv)]
  apply integral_congr_ae
  filter_upwards [ind_ae hu,ind_ae hv] with x hx hy
  by_cases ht : x ∈ U <;> by_cases hs : x ∈ V <;>
    simp [hx,hy,Set.indicator,ht,hs]

theorem correlation (hu : MeasurableSet U) (hv : MeasurableSet V) :
    HasSum (fun k => conj (coeff U k) * coeff V k) (haarAddCircle.real (U ∩ V) : ℂ) := by
  have hs := fourierBasis.hasSum_inner_mul_inner (ind hu) (ind hv)
  rw [ind_inner hu hv] at hs
  simpa only [← inner_conj_symm (ind hu) _,ind_coeff] using hs

theorem energy (hu : MeasurableSet U) (S : Finset ℤ) :
    ∑ k ∈ S, ‖coeff U k‖^2 ≤ haarAddCircle.real U := by
  have hs := Complex.hasSum_re (correlation hu hu)
  simp only [Set.inter_self,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re] at hs
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)

theorem coeff_unit (U : Set (AddCircle T)) (k : ℤ) :
    ‖coeff U k‖ ≤ haarAddCircle.real U := by
  simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const
    (μ := haarAddCircle) (s := U) (f := ⇑(fourier (-k))) (measure_lt_top _ _)
    (fun x _ => (show ‖fourier (-k) x‖ ≤ 1 by simp [fourier_apply]))
end
end Liouville.Spectrum
