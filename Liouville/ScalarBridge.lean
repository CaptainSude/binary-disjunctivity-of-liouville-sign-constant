import Liouville.ScalarConstraint
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : TilePredictor k X Q}

namespace ScalarData
variable {V : Type} [AddCommGroup V] [Module ℝ V] (D : ScalarData V) (hm : MertensInput)

structure Tiles where
  space : ℕ → Submodule ℝ (D.slices hm).S.H
  closed : ∀ i, IsClosed (space i : Set (D.slices hm).S.H)
  base : ∀ x, x ∈ space 0
  source : ℕ → Set (D.slices hm).S.H
  bounded : ∀ i, source i ⊆ (D.A hm).G
  dense : ∀ i, (space i : Set (D.slices hm).S.H) ⊆
    closure {z | ∃ (r : ℝ) (y : (D.slices hm).S.H), y ∈ source i ∧ z = r • y}
  groups : ∀ i x, x ∈ source i →
    (D.A hm).ProjectedGroups x (D.raw hm x) (space (i+1)) (D.embed hm)

def extension (T : D.Tiles hm) : (D.A hm).Extension where
  space := T.space
  closed := T.closed
  base := T.base
  source := T.source
  bounded := T.bounded
  dense := T.dense
  raw := D.raw hm
  ordinary := D.embed hm
  ordinary_read _ hx := D.plain_read hm hx
  raw_read _ hx := D.raw_read hm hx
  pair_read _ hx _ hy := D.pair_read hm hx hy
  groups := T.groups

def readings : (D.A hm).OrdinaryData (D.K hm) :=
  (D.slices hm).ordinaryData ((D.slices hm).operators hm) hm (Set.Subset.refl _)

structure Realization (S : SeedLimits P) where
  T : D.Tiles hm
  convex : Convex ℝ D.B
  clipped : D.ClosedClips
  ψ : ℕ → ℕ
  grows : Tendsto ψ atTop atTop
  exponent : D.a = P.a
  sample : ∀ n, D.W.X n = X (S.φ (ψ n))
  values : ∀ n, D.v D.seed n = P.g (S.φ (ψ n))
  tile : ℕ → Set (D.slices hm).S.H
  subset : ∀ i, tile i ⊆ (D.A hm).G
  approx : ∀ i, D.K hm ∩ (T.space i : Set (D.slices hm).S.H) ⊆ closure (tile i)
  tests : ∀ v ∈ D.K hm, (D.A hm).U v = v → (∀ i, v ∈ T.space i) →
    ∀ c : ℕ → (D.slices hm).S.H, (∀ a, c a ∈ tile (4*(a+1)+2)) →
    (∀ a, ‖v - c a‖ < tolerance a) →
    ∀ R : ((D.extension hm T).generators hm (D.readings hm)).Comparisons v c, ReturnData R

def realize {S : SeedLimits P} (R : D.Realization hm S) : (D.world hm).Realization hm S := by
  let C := D.cuts hm R.convex R.clipped
  exact ⟨D.extension hm R.T,D.K hm,Set.Subset.refl _,isClosed_closure,D.convex_K hm R.convex,
    C.clip,C.cut,C.inside,C.comm,C.nearest,D.seed_mem hm,R.ψ,R.grows,R.exponent,R.sample,
    R.values,R.tile,R.subset,R.approx,R.tests⟩
end ScalarData

def ScalarInput (hm : MertensInput) (k : ℕ) (structured : TestClass) : Prop :=
  ∀ w : Fin k → Bit, ∀ A : WindowCore w, A.τ < 1/2 → structured A.family.allowed →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ P : TilePredictor k (A.X ∘ φ) (A.Q ∘ φ), ∀ S : SeedLimits P,
        ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (D : ScalarData V),
          Nonempty (D.Realization hm S)

theorem ScalarInput.gram {hm : MertensInput} {structured : TestClass}
    (h : ScalarInput hm k structured) : GramInput hm k structured := by
  intro w A ht hs φ hφ
  obtain ⟨P,hP⟩ := h w A ht hs φ hφ
  refine ⟨P,fun S => ?_⟩
  obtain ⟨V,hV,mV,D,⟨R⟩⟩ := hP S
  exact ⟨D.world hm,⟨D.realize hm R⟩⟩

theorem disjunctive_of_scalars (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, (∀ allowed, structured allowed → RealCovers allowed) ∧
      FirstInputs k structured ∧ ScalarInput hm k structured) : Disjunctive number := by
  apply disjunctive_of_gram odd pnt hm
  intro k hk
  obtain ⟨s,hs,hf,hc⟩ := inputs k hk
  exact ⟨s,hs,hf,hc.gram⟩

end
end Liouville
