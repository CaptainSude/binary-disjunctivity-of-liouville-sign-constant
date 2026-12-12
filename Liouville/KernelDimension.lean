import Liouville.FilteredBridge
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace Liouville.Subgrid
noncomputable section
variable {G H E : Type} [Group G] [Group H] [AddCommGroup E] [Module ℝ E]
    (logCoord : G → E) (ι : H →* G)

def coordSpace := Submodule.span ℝ (Set.range (fun x => logCoord (ι x)))

def coordDim := Module.finrank ℝ (coordSpace logCoord ι)

theorem coord_mem (x : H) : logCoord (ι x) ∈ coordSpace logCoord ι :=
  Submodule.subset_span ⟨x,rfl⟩

def restrictedMap (D : Direction H) := ι.comp D.kernel.subtype

def LinearCharacter (D : Direction H) :=
  ∃ L : E →ₗ[ℝ] ℝ, ∀ x, L (logCoord (ι x)) = D.χ x

theorem kernel_strict {D : Direction H} (h : LinearCharacter logCoord ι D) :
    coordSpace logCoord (restrictedMap ι D) < coordSpace logCoord ι := by
  obtain ⟨L,hL⟩ := h
  have hker : coordSpace logCoord (restrictedMap ι D) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    exact (hL x.val).trans x.property
  refine lt_of_le_not_ge ?_ ?_
  · apply Submodule.span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  intro he
  have hx := LinearMap.mem_ker.mp (hker (he (coord_mem logCoord ι (D.line 1))))
  rw [hL,D.section_eq] at hx
  exact one_ne_zero hx

variable [FiniteDimensional ℝ E]

theorem kernel_dim {D : Direction H} (h : LinearCharacter logCoord ι D) :
    coordDim logCoord (restrictedMap ι D) < coordDim logCoord ι :=
  Submodule.finrank_lt_finrank_of_lt (kernel_strict logCoord ι h)

theorem dim_zero (hl : Function.Injective logCoord) (hi : Function.Injective ι)
    (h : coordDim logCoord ι = 0) : Subsingleton H := by
  have he := Submodule.finrank_eq_zero.mp (show Module.finrank ℝ (coordSpace logCoord ι) = 0 from h)
  have hz (x : H) : logCoord (ι x) = 0 := by
    have hm := coord_mem logCoord ι x
    rwa [he,Submodule.mem_bot] at hm
  exact ⟨fun x y => hi (hl ((hz x).trans (hz y).symm))⟩

end
end Liouville.Subgrid
