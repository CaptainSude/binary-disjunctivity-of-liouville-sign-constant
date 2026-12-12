import Liouville.BuildModel
import Liouville.ArrayBridge
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : TilePredictor k X Q}

structure SliceWorld where
  V : Type
  [add : AddCommGroup V]
  [moduleV : Module ℝ V]
  E : Type
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  [completeE : CompleteSpace E]
  data : SliceData V E

attribute [local instance] SliceWorld.add SliceWorld.moduleV SliceWorld.nE SliceWorld.iE
  SliceWorld.completeE

namespace SliceWorld
variable (W : SliceWorld) (hm : MertensInput)

def A := W.data.model hm (W.data.operators hm)
def generators := W.data.S.inc '' W.data.B

def O {D : Set W.data.S.H} (hd : D ⊆ closure W.generators) : (W.A hm).OrdinaryData D :=
  W.data.ordinaryData (W.data.operators hm) hm hd

structure Realization (S : SeedLimits P) where
  T : (W.A hm).Extension
  D : Set W.data.S.H
  dense : D ⊆ closure W.generators
  closed : IsClosed D
  convex : Convex ℝ D
  clip : W.data.S.H → W.data.S.H
  cut : ℕ → W.E → W.E
  inside : ∀ y, clip y ∈ D
  comm : ∀ j y, (W.A hm).J j (clip y) = cut j ((W.A hm).J j y)
  nearest : ∀ j x, x ∈ D → ∀ z, ‖z - cut j z‖ ≤ ‖(W.A hm).R j x - z‖
  member : W.data.S.inc W.data.seed ∈ D
  ψ : ℕ → ℕ
  grows : Tendsto ψ atTop atTop
  exponent : W.data.a = P.a
  sample : ∀ n, W.data.X n = X (S.φ (ψ n))
  values : ∀ n, W.data.v W.data.seed n = P.g (S.φ (ψ n))
  tile : ℕ → Set W.data.S.H
  subset : ∀ i, tile i ⊆ W.generators
  approx : ∀ i, D ∩ T.W i ⊆ closure (tile i)
  tests : ∀ v ∈ D, (W.A hm).U v = v → (∀ i, v ∈ T.W i) →
    ∀ c : ℕ → W.data.S.H, (∀ a, c a ∈ tile (4*(a+1)+2)) → (∀ a, ‖v - c a‖ < tolerance a) →
    ∀ R : (T.generators hm (W.O hm dense)).Comparisons v c, ReturnData R

def arrays {S : SeedLimits P} (R : W.Realization hm S) : ArrayRealization hm S := by
  refine ⟨W.data.S.H,W.E,W.A hm,R.T,R.D,W.O hm R.dense,R.closed,R.convex,
    R.clip,R.cut,R.inside,R.comm,R.nearest,W.data.S.inc W.data.seed,R.member,
    ⟨W.data.seed,W.data.member,rfl⟩,R.ψ,R.grows,R.exponent,R.sample,?_,
    R.tile,R.subset,R.approx,R.tests⟩
  intro n
  exact (congrFun (W.data.seed_read (W.data.operators hm) hm) n).trans (R.values n)
end SliceWorld

def GramInput (hm : MertensInput) (k : ℕ) (structured : TestClass) : Prop :=
  ∀ w : Fin k → Bit, ∀ A : WindowCore w, A.τ < 1/2 → structured A.family.allowed →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ P : TilePredictor k (A.X ∘ φ) (A.Q ∘ φ), ∀ S : SeedLimits P,
        ∃ W : SliceWorld, Nonempty (W.Realization hm S)

theorem GramInput.arrays {hm : MertensInput} {structured : TestClass}
    (h : GramInput hm k structured) : ArrayInput hm k structured := by
  intro w A ht hs φ hφ
  obtain ⟨P,hP⟩ := h w A ht hs φ hφ
  refine ⟨P,fun S => ?_⟩
  obtain ⟨W,⟨R⟩⟩ := hP S
  exact ⟨W.arrays hm R⟩

theorem disjunctive_of_gram (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, (∀ allowed, structured allowed → RealCovers allowed) ∧
      FirstInputs k structured ∧ GramInput hm k structured) : Disjunctive number := by
  apply disjunctive_of_arrays odd pnt hm
  intro k hk
  obtain ⟨s,hs,hf,hc⟩ := inputs k hk
  exact ⟨s,hs,hf,hc.arrays⟩

end
end Liouville
