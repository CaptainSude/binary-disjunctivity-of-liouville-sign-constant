import Liouville.GeneratedBridge
import Liouville.OrbitCover
namespace Liouville
open Filter Topology Windows Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks}

structure OrbitPredictor (k : ℕ) (X : ℕ → ℕ) (Q : Marks) where
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  g : Rows
  bound : ∀ n t, |g n t| ≤ 1
  close : ∀ᶠ n in atTop, meanOn (X n)
    (fun t => |readTape (Q n) t - g n t|) ≤ 1/(2*k)
  rows : LocalRows a X g

namespace OrbitPredictor
variable (P : OrbitPredictor k X Q) (hx : Tendsto X atTop atTop)

def predictor : TilePredictor k X Q :=
  ⟨P.a,P.pos,P.small,P.g,P.bound,P.close,fun _ he => (P.rows.blocks P.pos hx).tile he⟩

structure Library (S : SeedLimits (P.predictor hx)) where
  other : ℕ → Rows
  bound : ∀ i, Generated.Bounded (other i) 1
  rows : ∀ i, LocalRows P.a (X ∘ S.φ) (other i)
  depth : ℕ → ℕ

variable {P hx} {S : SeedLimits (P.predictor hx)}

def Library.atoms (L : P.Library hx S) : Generated.Atoms S where
  seed_stride := fun ε he => S.mono.tendsto_atTop.eventually
    ((P.rows.blocks P.pos hx).stride P.pos hx ε he)
  other := L.other
  bound := L.bound
  short i := ((L.rows i).blocks P.pos (hx.comp S.mono.tendsto_atTop)).short P.pos
    (hx.comp S.mono.tendsto_atTop)
  stride i := ((L.rows i).blocks P.pos (hx.comp S.mono.tendsto_atTop)).stride P.pos
    (hx.comp S.mono.tendsto_atTop)

def Library.estimates (L : P.Library hx S) (hm : MertensInput) : Prop :=
  let D := L.atoms.basis hx
  ∃ h : D.CountableTests hm L.depth, Nonempty (D.SampleReturns hm L.depth h)

end OrbitPredictor

def OrbitInput (hm : MertensInput) (k : ℕ) (structured : TestClass) : Prop :=
  ∀ w : Fin k → Bit, ∀ A : WindowCore w, A.τ < 1/2 → structured A.family.allowed →
    ∀ φ : ℕ → ℕ, ∀ hφ : StrictMono φ,
      ∃ P : OrbitPredictor k (A.X ∘ φ) (A.Q ∘ φ),
        let hx := A.grows.comp hφ.tendsto_atTop
        ∀ S : SeedLimits (P.predictor hx), ∃ L : P.Library hx S, L.estimates hm

theorem OrbitInput.generated {hm : MertensInput} {structured : TestClass}
    (h : OrbitInput hm k structured) : GeneratedInput hm k structured := by
  intro w A ht hs φ hφ
  obtain ⟨P,hP⟩ := h w A ht hs φ hφ
  refine ⟨P.predictor (A.grows.comp hφ.tendsto_atTop),fun S => ?_⟩
  obtain ⟨L,hL⟩ := hP S
  exact ⟨L.atoms,L.depth,hL⟩

theorem disjunctive_of_orbits (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, (∀ allowed, structured allowed → RealCovers allowed) ∧
      FirstInputs k structured ∧ OrbitInput hm k structured) : Disjunctive number := by
  apply disjunctive_of_generated odd pnt hm
  intro k hk
  obtain ⟨s,hs,hf,hc⟩ := inputs k hk
  exact ⟨s,hs,hf,hc.generated⟩

end
end Liouville
