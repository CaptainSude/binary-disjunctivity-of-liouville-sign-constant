import Liouville.KernelDimension
namespace Liouville.Subgrid
open scoped Pointwise
noncomputable section
variable {G H E : Type} [Group G] [Group H] [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {S : System k G} {T : System k H}

inductive RationalCut (Γ : Subgroup G) (logCoord : G → E) : Subgroup G → Prop
  | top : RationalCut Γ logCoord ⊤
  | cut {A B : Subgroup G} (ha : RationalCut Γ logCoord A)
      (L : E →ₗ[ℝ] ℝ)
      (add : ∀ x ∈ A, ∀ y ∈ A, L (logCoord (x*y)) = L (logCoord x) + L (logCoord y))
      (integral : ∀ x ∈ A, x ∈ Γ → ∃ z : ℤ, L (logCoord x) = z)
      (mem : ∀ x, x ∈ B ↔ x ∈ A ∧ L (logCoord x) = 0) :
      RationalCut Γ logCoord B

variable {logCoord : G → E} {ι : H →* G}

theorem RationalCut.restrict {Γ : Subgroup G} (h : RationalCut Γ logCoord ι.range)
    {D : Direction H} (hl : LinearCharacter logCoord ι D)
    (hz : ∀ x, ι x ∈ Γ → ∃ z : ℤ, D.χ x = z) :
    RationalCut Γ logCoord (restrictedMap ι D).range := by
  obtain ⟨L,hL⟩ := hl
  apply RationalCut.cut h L
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [← map_mul,hL,hL,hL,D.add]
  · rintro _ ⟨x,rfl⟩ hx
    rw [hL]
    exact hz x hx
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y.val,rfl⟩,(hL y.val).trans y.property⟩
  rintro ⟨⟨y,rfl⟩,hy⟩
  exact ⟨⟨y,(hL y).symm.trans hy⟩,rfl⟩

variable [TopologicalSpace G]

structure Embedded (P : Layers S) (Q : Layers T) (logCoord : G → E) (ι : H →* G) : Prop where
  injective : Function.Injective ι
  cut : RationalCut S.lattice logCoord ι.range
  lattice : ∀ x, x ∈ T.lattice ↔ ι x ∈ S.lattice
  layer : ∀ i x, x ∈ Q.group i ↔ ι x ∈ P.group i
  translate : ∃ K : Set G, IsCompact K ∧ ∀ ψ ∈ T.tests,
    ∃ φ ∈ S.tests, ∃ a ∈ K, ∀ h, ψ h = φ (a * ι h)

theorem Embedded.self (P : Layers S) (logCoord : G → E) :
    Embedded P P logCoord (MonoidHom.id G) := by
  refine ⟨fun _ _ he => he,?_,fun _ => Iff.rfl,fun _ _ => Iff.rfl,
    {1},isCompact_singleton,fun φ hφ => ⟨φ,hφ,1,rfl,fun h => by simp⟩⟩
  rw [show (MonoidHom.id G).range = ⊤ from by
    ext x
    exact ⟨fun _ => trivial,fun _ => ⟨x,rfl⟩⟩]
  exact RationalCut.top

variable [ContinuousMul G]

theorem Embedded.lower {P : Layers S} {Q : Layers T} (h : Embedded P Q logCoord ι)
    {D : Direction H} (hl : LinearCharacter logCoord ι D)
    (hz : ∀ x ∈ T.lattice, ∃ z : ℤ, D.χ x = z)
    (ht : Continuous (fun t => ι (D.line t))) (m : ℕ) :
    Embedded P (Q.lower D m) logCoord (restrictedMap ι D) := by
  refine ⟨h.injective.comp D.kernel.subtype_injective,
    h.cut.restrict hl (fun x hx => hz _ ((h.lattice x).mpr hx)),
    fun x => h.lattice x.val,fun i x => h.layer i x.val,?_⟩
  obtain ⟨K,hK,hψ⟩ := h.translate
  refine ⟨K * ((fun t => ι (D.line t)) '' Set.Icc (0:ℝ) m),hK.mul (isCompact_Icc.image ht),?_⟩
  rintro _ ⟨ψ,hψ',t,hlo,hhi,rfl⟩
  obtain ⟨φ,hφ,a,ha,he⟩ := hψ ψ hψ'
  refine ⟨φ,hφ,a*ι (D.line t),Set.mem_mul.mpr ⟨a,ha,_,⟨t,⟨hlo,hhi.le⟩,rfl⟩,rfl⟩,fun x => ?_⟩
  simp only [he,map_mul,mul_assoc,restrictedMap,MonoidHom.comp_apply,Subgroup.subtype_apply]

end
end Liouville.Subgrid
