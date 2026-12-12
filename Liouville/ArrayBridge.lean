import Liouville.ArrayGenerators
import Liouville.GeneratorBridge
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : TilePredictor k X Q}

/-- The generator arrays may live on a further subsequence, preserving the
chosen band exponent and the actual seed array. -/
structure ArrayRealization (hm : MertensInput) (S : SeedLimits P) where
  H : Type
  E : Type
  [nH : NormedAddCommGroup H]
  [iH : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  A : ArrayModel H E
  T : A.Extension
  D : Set H
  O : A.OrdinaryData D
  closed : IsClosed D
  convex : Convex ℝ D
  clip : H → H
  cut : ℕ → E → E
  inside : ∀ y, clip y ∈ D
  comm : ∀ j y, A.J j (clip y) = cut j (A.J j y)
  nearest : ∀ j x, x ∈ D → ∀ z, ‖z - cut j z‖ ≤ ‖A.R j x - z‖
  seed : H
  member : seed ∈ D
  generator : seed ∈ A.G
  ψ : ℕ → ℕ
  grows : Tendsto ψ atTop atTop
  exponent : A.a = P.a
  sample : ∀ n, A.X n = X (S.φ (ψ n))
  values : ∀ n, A.v seed n = P.g (S.φ (ψ n))
  tile : ℕ → Set H
  subset : ∀ i, tile i ⊆ A.G
  approx : ∀ i, D ∩ T.W i ⊆ closure (tile i)
  tests : ∀ v ∈ D, A.U v = v → (∀ i, v ∈ T.W i) →
    ∀ c : ℕ → H, (∀ a, c a ∈ tile (4*(a+1)+2)) → (∀ a, ‖v - c a‖ < tolerance a) →
    ∀ R : (T.generators hm O).Comparisons v c, ReturnData R

attribute [local instance] ArrayRealization.nH ArrayRealization.iH ArrayRealization.complete
  ArrayRealization.nE ArrayRealization.iE

theorem ArrayRealization.realized {hm : MertensInput} {S : SeedLimits P}
    (R : ArrayRealization hm S) : Nonempty (Realized S) := by
  refine ⟨⟨R.H,R.E,R.T.counts hm,R.D,R.closed,R.convex,R.clip,R.cut,R.inside,R.comm,
    R.nearest,R.T.generators hm R.O,R.seed,R.member,R.tile,R.subset,R.approx,R.tests,?_⟩⟩
  intro j
  have ht := R.A.slice R.seed R.generator j
  simp_rw [R.exponent,R.sample,R.values] at ht
  exact tendsto_nhds_unique ht ((S.sign_slice j).comp R.grows)

def ArrayInput (hm : MertensInput) (k : ℕ) (structured : TestClass) : Prop :=
  ∀ w : Fin k → Bit, ∀ A : WindowCore w, A.τ < 1/2 → structured A.family.allowed →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ P : TilePredictor k (A.X ∘ φ) (A.Q ∘ φ), ∀ S : SeedLimits P, Nonempty (ArrayRealization hm S)

theorem ArrayInput.generators {hm : MertensInput} {structured : TestClass}
    (h : ArrayInput hm k structured) : GeneratorInput k structured := by
  intro w A ht hs φ hφ
  obtain ⟨P,hP⟩ := h w A ht hs φ hφ
  exact ⟨P,fun S => (hP S).elim fun R => R.realized⟩

theorem disjunctive_of_arrays (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, (∀ allowed, structured allowed → RealCovers allowed) ∧
      FirstInputs k structured ∧ ArrayInput hm k structured) : Disjunctive number := by
  apply disjunctive_of_generators odd pnt hm
  intro k hk
  obtain ⟨s,hs,hf,hc⟩ := inputs k hk
  exact ⟨s,hs,hf,hc.generators⟩

end
end Liouville
