import Liouville.SpectrumParseval
namespace Liouville.Spectrum
open MeasureTheory Collision AddCircle
open scoped ComplexConjugate
noncomputable section
variable {T : ℝ} [hT : Fact (0 < T)]

variable {Y : ℝ} {D : ℕ} {U V : Set ℝ}

omit hT in
theorem inside (hy : 0 < Y) (ht : T = 32*Y) (hu : SimpleSet Y D U) :
    U ⊆ Set.Ioc (-16*Y) (-16*Y+T) := by
  intro x hx
  obtain ⟨hl,hr⟩ := hu.1 hx
  constructor <;> linarith

theorem profile (hy : 0 < Y) (ht : T = 32*Y) (hu : SimpleSet Y D U) :
    Profile (volume.real U / T) (Y^D) (coeff (project T U)) := by
  have hc := compact_simple hu
  have hm := (compact_project T hc).measurableSet
  rw [← project_mass hc (inside hy ht hu)]
  refine ⟨measureReal_nonneg,coeff_unit _,energy hm,?_⟩
  intro k hk
  let f := fun t : ℝ => fourier (-k) (t : AddCircle T)
  have hf : Continuous f := (fourier (-k)).continuous.comp (AddCircle.continuous_mk' T)
  have hs := cancel hu hf (fun t => by unfold f; rw [fourier_apply,Circle.norm_coe]) (h := T/2/↑(-k))
    (fun t => by unfold f; rw [AddCircle.coe_add,fourier_add_half_inv_index (neg_ne_zero.mpr hk) hT.out])
  have hp := hT.out
  rw [coeff,project_integral hc (inside hy ht hu),norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/T)).trans
  rw [abs_div,abs_of_pos (by positivity : 0 < T/2),Int.cast_neg,abs_neg,← Int.cast_abs,
    ← Int.natCast_natAbs,Int.cast_natCast,den]
  have ha : 1 ≤ (k.natAbs:ℝ) := by exact_mod_cast (show 1 ≤ k.natAbs by omega)
  have hb : 0 < (k.natAbs:ℝ) := by linarith
  field_simp
  nlinarith

theorem overlap (hy : 0 < Y) (ht : T = 32*Y) (hu : SimpleSet Y D U)
    (hv : SimpleSet Y D V) (h : ℝ) :
    volume.real {t : ℝ | t ∈ U ∧ t+h ∈ V} / T ≤
      haarAddCircle.real (project T U ∩ slide (project T V) ↑h) := by
  have hc := (compact_simple hu).inter_right (slide_compact (compact_simple hv) h).isClosed
  change volume.real (U ∩ slide V h) / T ≤ _
  rw [← project_mass hc (Set.Subset.trans Set.inter_subset_left (inside hy ht hu))]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro _ ⟨t,⟨hu',hv'⟩,rfl⟩
  exact ⟨⟨t,hu',rfl⟩,t+h,hv',AddCircle.coe_add T t h⟩
end
end Liouville.Spectrum
