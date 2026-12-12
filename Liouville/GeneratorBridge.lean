import Liouville.SeedLimits
import Liouville.SliceModel
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : TilePredictor k X Q}

/-- Realize the scalar seed limits in the model with return data. -/
structure Realized (S : SeedLimits P) where
  H : Type
  E : Type
  [nH : NormedAddCommGroup H]
  [iH : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  C : CountModel H E
  D : Set H
  closed : IsClosed D
  convex : Convex ℝ D
  clip : H → H
  cut : ℕ → E → E
  inside : ∀ y, clip y ∈ D
  comm : ∀ j y, C.J j (clip y) = cut j (C.J j y)
  nearest : ∀ j x, x ∈ D → ∀ z, ‖z - cut j z‖ ≤ ‖C.R j x - z‖
  generators : Generators C D
  seed : H
  member : seed ∈ D
  tile : ℕ → Set H
  subset : ∀ i, tile i ⊆ generators.G
  approx : ∀ i, D ∩ C.W i ⊆ closure (tile i)
  tests : ∀ v ∈ D, C.U v = v → (∀ i, v ∈ C.W i) →
    ∀ c : ℕ → H, (∀ a, c a ∈ tile (4*(a+1)+2)) → (∀ a, ‖v - c a‖ < tolerance a) →
    ∀ R : generators.Comparisons v c, ReturnData R
  identify : ∀ j, C.L j seed = S.L j

attribute [local instance] Realized.nH Realized.iH Realized.complete Realized.nE Realized.iE

theorem Realized.model {S : SeedLimits P} (R : Realized S) (hm : MertensInput)
    (hx : Tendsto X atTop atTop) : Nonempty (SliceModel k X Q) := by
  refine ⟨⟨R.H,R.E,R.C,R.D,R.closed,R.convex,R.clip,R.cut,R.inside,R.comm,R.nearest,
    R.generators,R.seed,R.member,R.tile,R.subset,R.approx,R.tests,S.φ,S.mono.tendsto_atTop,
    P.a,P.pos,P.small,P.g ∘ S.φ,fun n => P.bound _,S.mono.tendsto_atTop.eventually P.close,
    fun ε he => S.mono.tendsto_atTop.eventually (P.nets ε he),?_⟩⟩
  intro j
  rw [R.identify]
  exact (slice_conditional hm P.pos P.small (hx.comp S.mono.tendsto_atTop)).mpr (S.sign_slice j)

def GeneratorInput (k : ℕ) (structured : TestClass) : Prop :=
  ∀ w : Fin k → Bit, ∀ A : WindowCore w, A.τ < 1/2 → structured A.family.allowed →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ P : TilePredictor k (A.X ∘ φ) (A.Q ∘ φ), ∀ S : SeedLimits P, Nonempty (Realized S)

theorem GeneratorInput.slices {structured : TestClass} (h : GeneratorInput k structured)
    (hm : MertensInput) : SliceInput k structured := by
  intro w A ht hs φ hφ
  have hx := A.grows.comp hφ.tendsto_atTop
  obtain ⟨P,hr⟩ := h w A ht hs φ hφ
  obtain ⟨S⟩ := P.limits hm hx
  obtain ⟨R⟩ := hr S
  exact R.model hm hx

theorem disjunctive_of_generators (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, (∀ allowed, structured allowed → RealCovers allowed) ∧
      FirstInputs k structured ∧ GeneratorInput k structured) : Disjunctive number := by
  apply disjunctive_of_slices odd pnt hm
  intro k hk
  obtain ⟨s,hs,hf,hc⟩ := inputs k hk
  exact ⟨s,hs,hf,hc.slices hm⟩

end
end Liouville
