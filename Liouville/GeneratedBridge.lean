import Liouville.CountableTests
namespace Liouville
open Filter Topology Windows Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : TilePredictor k X Q}

namespace Generated

structure Atoms (S : SeedLimits P) where
  seed_stride : StrideBlocks P.a (X ∘ S.φ) (P.g ∘ S.φ)
  other : ℕ → Rows
  bound : ∀ i, Bounded (other i) 1
  short : ∀ i, ShortBlocks P.a (X ∘ S.φ) (other i)
  stride : ∀ i, StrideBlocks P.a (X ∘ S.φ) (other i)

namespace Atoms
variable {S : SeedLimits P} (G : Atoms S) (hx : Tendsto X atTop atTop)

def basis : Basis where
  X := X ∘ S.φ
  grows := hx.comp S.mono.tendsto_atTop
  a := P.a
  pos := P.pos
  small := P.small
  g := fun i => Nat.casesOn i (P.g ∘ S.φ) G.other
  bound := by
    rintro (_|i)
    · exact fun n => P.bound (S.φ n)
    · exact G.bound i
  short := by
    rintro (_|i)
    · have hb : Tendsto (fun n => blockLen P.a (X (S.φ n))) atTop atTop :=
        tendsto_nat_floor_atTop.comp ((radius_grows P.pos).comp (hx.comp S.mono.tendsto_atTop))
      exact fun ε he => splice_eventually hb he (S.mono.tendsto_atTop.eventually (P.nets ε he))
    · exact G.short i
  stride := by
    rintro (_|i)
    · exact G.seed_stride
    · exact G.stride i

def witness (hm : MertensInput) (depth : ℕ → ℕ)
    (h : (G.basis hx).CountableTests hm depth)
    (r : (G.basis hx).SampleReturns hm depth h) : SampleWitness hm S :=
  ⟨space (G.basis hx).g,(G.basis hx).family,convex_ball _,(G.basis hx).clips,
    rfl,fun _ => rfl,fun _ => rfl,(G.basis hx).sampleReturnModel hm depth h r⟩

end Atoms
end Generated

def GeneratedInput (hm : MertensInput) (k : ℕ) (structured : TestClass) : Prop :=
  ∀ w : Fin k → Bit, ∀ A : WindowCore w, A.τ < 1/2 → structured A.family.allowed →
    ∀ φ : ℕ → ℕ, ∀ hφ : StrictMono φ,
      ∃ P : TilePredictor k (A.X ∘ φ) (A.Q ∘ φ), ∀ S : SeedLimits P,
        ∃ G : Generated.Atoms S, ∃ depth : ℕ → ℕ,
          let D := G.basis (A.grows.comp hφ.tendsto_atTop)
          ∃ h : D.CountableTests hm depth, Nonempty (D.SampleReturns hm depth h)

theorem GeneratedInput.samples {hm : MertensInput} {structured : TestClass}
    (h : GeneratedInput hm k structured) : SampleInput hm k structured := by
  intro w A ht hs φ hφ
  obtain ⟨P,hP⟩ := h w A ht hs φ hφ
  refine ⟨P,fun S => ?_⟩
  obtain ⟨G,d,hg,⟨hr⟩⟩ := hP S
  exact ⟨G.witness (A.grows.comp hφ.tendsto_atTop) hm d hg hr⟩

theorem disjunctive_of_generated (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, (∀ allowed, structured allowed → RealCovers allowed) ∧
      FirstInputs k structured ∧ GeneratedInput hm k structured) : Disjunctive number := by
  apply disjunctive_of_samples odd pnt hm
  intro k hk
  obtain ⟨s,hs,hf,hc⟩ := inputs k hk
  exact ⟨s,hs,hf,hc.samples⟩

end
end Liouville
