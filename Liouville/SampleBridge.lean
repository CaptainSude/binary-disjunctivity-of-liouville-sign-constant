import Liouville.SampleData
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : TilePredictor k X Q}

namespace ScalarData
variable {V : Type} [AddCommGroup V] [Module ℝ V] (D : ScalarData V) (hm : MertensInput)

/-- Remaining tile and return hypotheses after extracting all scalar limits. -/
structure ReturnModel where
  T : D.Tiles hm
  tile : ℕ → Set (D.slices hm).S.H
  subset : ∀ i, tile i ⊆ (D.A hm).G
  approx : ∀ i, D.K hm ∩ (T.space i : Set (D.slices hm).S.H) ⊆ closure (tile i)
  tests : ∀ v ∈ D.K hm, (D.A hm).U v = v → (∀ i, v ∈ T.space i) →
    ∀ c : ℕ → (D.slices hm).S.H, (∀ a, c a ∈ tile (4*(a+1)+2)) →
    (∀ a, ‖v - c a‖ < tolerance a) →
    ∀ R : ((D.extension hm T).generators hm (D.readings hm)).Comparisons v c, ReturnData R

end ScalarData

structure SampleWitness (hm : MertensInput) (S : SeedLimits P) where
  V : Type
  [add : AddCommGroup V]
  [moduleV : Module ℝ V]
  F : Sample.Family V
  convex : Convex ℝ F.B
  clipped : ∀ y, ∃ w ∈ F.B, F.v w = fun n t => unitClip (F.v y n t)
  exponent : F.a = P.a
  sample : ∀ n, F.X n = X (S.φ n)
  values : ∀ n, F.v F.seed n = P.g (S.φ n)
  returns : (F.data F.chosen).ReturnModel hm

attribute [local instance] SampleWitness.add SampleWitness.moduleV

def SampleWitness.realize {hm : MertensInput} {S : SeedLimits P} (A : SampleWitness hm S) :
    (A.F.data A.F.chosen).Realization hm S :=
  ⟨A.returns.T,A.convex,A.F.clips A.F.chosen A.clipped,A.F.chosen.φ,
    A.F.chosen.mono.tendsto_atTop,A.exponent,fun n => A.sample (A.F.chosen.φ n),
    fun n => A.values (A.F.chosen.φ n),A.returns.tile,A.returns.subset,
    A.returns.approx,A.returns.tests⟩

def SampleInput (hm : MertensInput) (k : ℕ) (structured : TestClass) : Prop :=
  ∀ w : Fin k → Bit, ∀ A : WindowCore w, A.τ < 1/2 → structured A.family.allowed →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ P : TilePredictor k (A.X ∘ φ) (A.Q ∘ φ), ∀ S : SeedLimits P,
        Nonempty (SampleWitness hm S)

theorem SampleInput.scalar {hm : MertensInput} {structured : TestClass}
    (h : SampleInput hm k structured) : ScalarInput hm k structured := by
  intro w A ht hs φ hφ
  obtain ⟨P,hP⟩ := h w A ht hs φ hφ
  refine ⟨P,fun S => ?_⟩
  obtain ⟨W⟩ := hP S
  exact ⟨W.V,W.add,W.moduleV,W.F.data W.F.chosen,⟨W.realize⟩⟩

theorem disjunctive_of_samples (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, (∀ allowed, structured allowed → RealCovers allowed) ∧
      FirstInputs k structured ∧ SampleInput hm k structured) : Disjunctive number := by
  apply disjunctive_of_scalars odd pnt hm
  intro k hk
  obtain ⟨s,hs,hf,hc⟩ := inputs k hk
  exact ⟨s,hs,hf,hc.scalar⟩

end
end Liouville
