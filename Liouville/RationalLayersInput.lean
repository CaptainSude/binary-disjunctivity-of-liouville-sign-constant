import Liouville.AmbientKernel
namespace Liouville.Subgrid
open Interval
noncomputable section
variable {G H E : Type} [Group G] [Group H] [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {S : System k G} {T : System k H}

structure RealCharacter (T : System k H) (logCoord : G → E) (ι : H →* G) where
  χ : H → ℝ
  add : ∀ x y, χ (x*y) = χ x + χ y
  nonzero : ∃ x, χ x ≠ 0
  integral : ∀ x ∈ T.lattice, ∃ z : ℤ, χ x = z
  linear : ∃ L : E →ₗ[ℝ] ℝ, ∀ x, L (logCoord (ι x)) = χ x

variable [TopologicalSpace G]

structure RationalLayers (P : Layers S) (logCoord : G → E) : Prop where
  faithful : Function.Injective logCoord
  initial : P.group 0 = ⊤
  finite : ∃ d, P.group (d+1) = ⊥
  spans : ∀ A, RationalCut S.lattice logCoord A → ∀ i x, x ∈ A → x ∈ P.group i →
    logCoord x ∈ Submodule.span ℝ (logCoord '' {y | y ∈ A ∧ y ∈ P.group i ∧ y ∈ S.lattice})
  flows : ∀ A, RationalCut S.lattice logCoord A → ∀ i x, x ∈ A → x ∈ P.group i →
    ∃ e : ℝ → G, Continuous e ∧ e 1 = x ∧ (∀ t u, e (t+u) = e t * e u) ∧
    (∀ t, e t ∈ A ∧ e t ∈ P.group i ∧ logCoord (e t) = t • logCoord x) ∧
    ∀ K : Set G, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ ∈ S.tests, ∀ a ∈ K, ∀ t u w, |φ (a*(e t*w)) - φ (a*(e u*w))| ≤ C*|t-u|

variable {P : Layers S} {Q : Layers T} {logCoord : G → E} {ι : H →* G}

theorem Embedded.last_layer (h : Embedded P Q logCoord ι) (hP : RationalLayers P logCoord)
    (U : RealCharacter T logCoord ι) :
    ∃ r, (∃ x ∈ Q.group r, U.χ x ≠ 0) ∧ ∀ x ∈ Q.group (r+1), U.χ x = 0 := by
  classical
  obtain ⟨d,hd⟩ := hP.finite
  let E' := fun i => ∃ x ∈ Q.group i, U.χ x ≠ 0
  have h₀ : E' 0 := by
    obtain ⟨x,hx⟩ := U.nonzero
    exact ⟨x,(h.layer _ _).mpr (by rw [hP.initial]; trivial),hx⟩
  let r := Nat.findGreatest E' d
  refine ⟨r,Nat.findGreatest_spec (Nat.zero_le _) h₀,fun x hx => ?_⟩
  by_cases hr : r+1 ≤ d
  · by_contra he
    have hle : r+1 ≤ r := Nat.le_findGreatest hr (show E' (r+1) from ⟨x,hx,he⟩)
    omega
  have hz : ι x ∈ P.group (d+1) := P.decreasing (by omega : d+1 ≤ r+1)
    ((h.layer _ _).mp hx)
  rw [hd,Subgroup.mem_bot] at hz
  have hx' : x = 1 := h.injective (by rw [map_one,hz])
  rw [hx']
  have ht := U.add 1 1
  rw [one_mul] at ht
  linarith

theorem Embedded.lattice_witness (h : Embedded P Q logCoord ι) (hP : RationalLayers P logCoord)
    (U : RealCharacter T logCoord ι) {r : ℕ} (hx : ∃ x ∈ Q.group r, U.χ x ≠ 0) :
    ∃ x ∈ Q.group r, x ∈ T.lattice ∧ U.χ x ≠ 0 := by
  classical
  obtain ⟨x,hx,hn⟩ := hx
  obtain ⟨L,hL⟩ := U.linear
  by_contra! hzero
  have hs := hP.spans ι.range h.cut r (ι x) ⟨x,rfl⟩ ((h.layer _ _).mp hx)
  have ht : Submodule.span ℝ
      (logCoord '' {y | y ∈ ι.range ∧ y ∈ P.group r ∧ y ∈ S.lattice}) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨z,rfl⟩,hz,hg⟩,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,hL]
    exact hzero z ((h.layer _ _).mpr hz) ((h.lattice z).mpr hg)
  exact hn ((hL _).symm.trans (LinearMap.mem_ker.mp (ht hs)))

end
end Liouville.Subgrid
