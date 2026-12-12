import Liouville.ObservationNet
import Liouville.ForecastBridge
namespace Liouville
noncomputable section

/-- A compact target and a progression-stable family of paths. A point
of a unit box describes each path, with polynomial sensitivity on prefixes. -/
structure OrbitCharts where
  Y : Type
  [metric : MetricSpace Y]
  [compact : CompactSpace Y]
  [inhabitedY : Nonempty Y]
  paths : Set (ℕ → Y)
  progression : ∀ p ∈ paths, ∀ u d : ℕ, 0 < d → (fun i => p (u+d*i)) ∈ paths
  m : ℕ
  pos : 0 < m
  d : ℕ
  r : ℕ
  C : ℝ
  nonneg : 0 ≤ C
  value : Fin m → (Fin d → ℝ) → ℕ → Y
  represent : ∀ p ∈ paths, ∃ l x, (∀ j, x j ∈ Set.Icc (0:ℝ) 1) ∧ p = value l x
  regular : ∀ l x y, (∀ j, x j ∈ Set.Icc (0:ℝ) 1) → (∀ j, y j ∈ Set.Icc (0:ℝ) 1) →
    ∀ δ : ℝ, (∀ j, |x j-y j| ≤ δ) → ∀ B : ℕ, 0 < B → ∀ t < B,
      dist (value l x t) (value l y t) ≤ C*(B:ℝ)^r*δ

namespace OrbitCharts
attribute [local instance] metric compact inhabitedY
variable (A : OrbitCharts) {K : ℝ}

def family (K : ℝ) : Set (ℕ → ℝ) :=
  {g | ∃ p ∈ A.paths, ∃ f : A.Y → ℝ, Observable K f ∧ g = f ∘ p}

theorem bound {g} (hg : g ∈ A.family K) (t : ℕ) : |g t| ≤ 1 := by
  obtain ⟨p,_,f,hf,rfl⟩ := hg
  exact hf.1 _

theorem finite_charts (hK : 0 ≤ K) {ε : ℝ} (he : 0 < ε) :
    Nonempty (Charts (A.family K) ε) := by
  obtain ⟨N,hN,F,hF,hfit⟩ := observation_net (Y := A.Y) hK he
  let Z := Fin A.m × Fin N
  let e := Fintype.equivFin Z
  haveI : Nonempty (Fin A.m) := ⟨⟨0,A.pos⟩⟩
  haveI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  refine ⟨⟨Fintype.card Z,Fintype.card_pos,A.d,A.r,K*A.C,mul_nonneg hK A.nonneg,
    fun l x t => F (e.symm l).2 (A.value (e.symm l).1 x t),?_,?_⟩⟩
  · rintro _ ⟨p,hp,f,hf,rfl⟩
    obtain ⟨l,x,hx,rfl⟩ := A.represent p hp
    obtain ⟨i,hi⟩ := hfit f hf
    refine ⟨e (l,i),x,hx,fun t => ?_⟩
    simp only [Equiv.symm_apply_apply,Function.comp_apply]
    exact hi _
  intro l x y hx hy δ hd B hb t ht
  apply ((hF _).2 _ _).trans
  apply (mul_le_mul_of_nonneg_left (A.regular _ x y hx hy δ hd B hb t ht) hK).trans_eq
  ring

def sequences (hK : 0 ≤ K) : OrbitClass where
  family := A.family K
  bounded _ hg := A.bound hg
  progression := by
    rintro _ ⟨p,hp,f,hf,rfl⟩ u d hd
    exact ⟨_,A.progression p hp u d hd,f,hf,rfl⟩
  nets ε he := (A.finite_charts hK (half_pos he)).some.cover (fun _ hg => A.bound hg) he

end OrbitCharts

/-- Limit the permitted charts to the degree and geometry used in the
inverse and return arguments. -/
def ChartClass (eligible : OrbitCharts → Prop) (O : OrbitClass) :=
  ∃ A : OrbitCharts, eligible A ∧ ∃ K : ℝ, ∃ hK : 0 ≤ K, O = A.sequences hK

end
end Liouville
