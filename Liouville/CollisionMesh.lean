import Liouville.CollisionScale
namespace Liouville.Collision
open Finset Polynomial Filter Topology
noncomputable section

structure Mesh extends Layout where
  cells : ℕ → Cells
  pieces : Fin V → ℕ → Finset ℕ
  valid : ∀ v, ∀ x ∈ S, pieces v x ⊆ (cells x).ids
  localize : ∀ v, ∀ x ∈ S, ∀ i ∈ pieces v x, |(cells x).left i| ≤ 1
  length : ∀ v, ∀ x ∈ S, occupied v x = ∑ i ∈ pieces v x, (cells x).width i
  mesh : ℝ
  fine : ∀ v, ∀ x ∈ S, ∀ i ∈ pieces v x, (cells x).width i ≤ mesh

namespace Mesh
variable (A : Mesh)

def Controlled (v : Fin A.V) (x n : ℕ) (r R : ℝ) :=
  ∀ (p : ℝ[X]) (K : ℝ), 0 ≤ K → p.natDegree ≤ n →
    (∀ i ∈ A.pieces v x, |p.eval (coord A.Y ((A.cells x).left i))| ≤ K) →
    ∀ s t : ℝ, |s| ≤ R → |t| ≤ R →
      |p.eval (coord A.Y s)| ≤ uniformCost r R K n ∧
      |p.eval (coord A.Y s)-p.eval (coord A.Y t)| ≤ 2*uniformCost r R K n * |s-t|

theorem control {v : Fin A.V} {x n : ℕ} {r R : ℝ} (hx : x ∈ A.S)
    (hr : 0 < r) (hf : A.mesh ≤ r) (hR : 1 ≤ R) (hy : 2*R ≤ A.Y)
    (ho : 2*r*((n+1:ℕ):ℝ) < A.occupied v x) : A.Controlled v x n r R := by
  intro p K hk hp hb s t hs ht
  apply extend hp A.positive hy (by linarith) hr hk _ hs ht
  rw [A.length v x hx] at ho
  exact (A.cells x).pack hr (n+1) (A.valid v x hx)
    (fun i hi => (A.fine v x hx i hi).trans hf)
    (fun i hi => ⟨(A.localize v x hx i hi).trans hR,hb i hi⟩) ho

def Rich (n : ℕ) (τ r R : ℝ) :=
  ∃ v, ∃ T ⊆ A.S, τ*A.Y < (T.card:ℝ) ∧
    ∀ x ∈ T, τ < A.occupied v x ∧ A.Controlled v x n r R

def MixingSequence (G : ℕ → Mesh) :=
  Layout.Regime (fun i => (G i).toLayout) ∧
    Tendsto (fun i => (G i).Y) atTop atTop ∧ Tendsto (fun i => (G i).mesh) atTop (𝓝 0)

structure Selection (A : Mesh) where
  v : Fin A.V
  T : Finset ℕ
  inside : T ⊆ A.S

def Selection.dense {A : Mesh} (s : Selection A) (τ : ℝ) :=
  τ*A.Y < (s.T.card:ℝ) ∧ ∀ x ∈ s.T, τ < A.occupied s.v x

def Propagation (G : ℕ → Mesh) :=
  ∃ (τ : ℝ) (N : ℕ) (s : ∀ i, Selection (G (i+N))), 0 < τ ∧
    (∀ i, (s i).dense τ) ∧ ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧
    ∀ R : ℝ, 1 ≤ R → ∀ᶠ i in atTop, ∀ x ∈ (s i).T,
      (G (i+N)).Controlled (s i).v x n r R

theorem MixingSequence.propagate {G : ℕ → Mesh} (h : MixingSequence G) : Propagation G := by
  obtain ⟨hm,hy,hf⟩ := h
  obtain ⟨τ,hτ,hs⟩ := hm.collision
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  have hu (i : ℕ) : ∃ s : Selection (G (i+N)), s.dense τ := by
    obtain ⟨v,T,ht,hc,ho⟩ := hN (i+N) (by omega)
    exact ⟨⟨v,T,ht⟩,hc,ho⟩
  choose s hd using hu
  have hl : Tendsto (fun i => i+N) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  refine ⟨τ,N,s,hτ,hd,fun n => ?_⟩
  let r := τ/(2*((n+1:ℕ):ℝ))
  have hr : 0 < r := by unfold r; positivity
  have he : 2*r*((n+1:ℕ):ℝ) = τ := by unfold r; field_simp
  refine ⟨r,hr,fun R hR => ?_⟩
  filter_upwards [(hy.comp hl).eventually (eventually_ge_atTop (2*R)),
    (hf.comp hl).eventually (gt_mem_nhds hr)] with i hY hsmall
  intro x hx
  apply (G (i+N)).control ((s i).inside hx) hr hsmall.le hR hY
  rw [he]
  exact (hd i).2 x hx

end Mesh
end
end Liouville.Collision
