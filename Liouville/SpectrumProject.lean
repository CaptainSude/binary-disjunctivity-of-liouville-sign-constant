import Liouville.SpectrumCancel
namespace Liouville.Spectrum
open MeasureTheory Collision AddCircle
open scoped ComplexConjugate
noncomputable section
variable {T : ℝ} [hT : Fact (0 < T)]

def project (T : ℝ) (U : Set ℝ) := ((↑) : ℝ → AddCircle T) '' U

theorem compact_project (T : ℝ) {U : Set ℝ} (hu : IsCompact U) :
    IsCompact (project T U) := hu.image (AddCircle.continuous_mk' T)

theorem restrict_project {a : ℝ} {U : Set ℝ} (hu : U ⊆ Set.Ioc a (a+T)) :
    Set.Ioc a (a+T) ∩ ((↑) : ℝ → AddCircle T) ⁻¹' project T U = U := by
  ext x
  constructor
  · rintro ⟨hx,y,hy,e⟩
    have he : (⟨y,hu hy⟩ : Set.Ioc a (a+T)) = ⟨x,hx⟩ :=
      (equivIoc T a).symm.injective e
    have hyx : y = x := congrArg Subtype.val he
    exact hyx ▸ hy
  · exact fun hx => ⟨hu hx,x,hx,rfl⟩

theorem project_integral {a : ℝ} {U : Set ℝ} (hc : IsCompact U)
    (hu : U ⊆ Set.Ioc a (a+T)) (f : AddCircle T → ℂ) :
    (∫ x in project T U, f x ∂haarAddCircle) = (1/T) • ∫ x in U, f ↑x := by
  have hm := (compact_project T hc).measurableSet
  have he := AddCircle.integral_preimage T a ((project T U).indicator f)
  have eq : (fun x : ℝ => (project T U).indicator f ↑x) =
      (((↑) : ℝ → AddCircle T) ⁻¹' project T U).indicator (fun x : ℝ => f ↑x) := by
    ext x
    by_cases hx : (x : AddCircle T) ∈ project T U <;> simp [Set.indicator,hx]
  rw [eq,setIntegral_indicator (show MeasurableSet (((↑) : ℝ → AddCircle T) ⁻¹' project T U) from hm.preimage (AddCircle.continuous_mk' T).measurable),
    restrict_project hu,volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal hT.out.le,integral_indicator hm] at he
  rw [he,smul_smul,one_div_mul_cancel hT.out.ne',one_smul]

theorem project_mass {a : ℝ} {U : Set ℝ} (hc : IsCompact U)
    (hu : U ⊆ Set.Ioc a (a+T)) :
    haarAddCircle.real (project T U) = volume.real U / T := by
  have he := project_integral hc hu (fun _ => 1)
  simp only [setIntegral_const,Complex.real_smul,mul_one,← Complex.ofReal_mul,
    Complex.ofReal_inj] at he
  rw [he]; ring
end
end Liouville.Spectrum
