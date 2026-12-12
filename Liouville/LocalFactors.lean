import Liouville.NetworkBridge
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section

variable {H : Type} [Group H]

theorem cancel_model {x y u e f γ δ : H} (hx : x = e*u*γ) (hy : y = f*u*δ) :
    x = (e*f⁻¹)*y*(δ⁻¹*γ) := by
  rw [hx,hy]
  group

variable {A : Mesh} {G : Graph A} {η : ℝ} {D : Packet A.S η} {k m j : ℕ}

def Factors (G : Graph A) (D : Packet A.S η) (k m j : ℕ) (H : Type) [Group H] :=
  ∃ (path : Pair → H) (model : Pair → Fin m → H) (small : Set H) (lattice : Subgroup H)
    (R : Pair → Pair → Prop) (color : Pair → Pair → Fin m),
    (∀ t ⊆ cell G D j, t.card = k+1 → Test R t) ∧
    (∀ i ∈ cell G D j, ∀ x ∈ cell G D j, R i x →
      ∃ e ∈ small, ∃ γ ∈ lattice, path x = e * model i (color i x) * γ) ∧
    ∀ x ∈ cell G D j, ∀ y ∈ cell G D j, ∀ e ∈ small, ∀ f ∈ small, ∀ γ ∈ lattice,
      path x = (e*f⁻¹)*path y*γ → (x.1,y.1) ∈ G.edges (y.2,x.2)

theorem Factors.witness (h : Factors G D k m j H) : Witness G D k m j := by
  obtain ⟨path,model,small,lattice,R,color,ht,hf,he⟩ := h
  refine ⟨R,color,ht,?_⟩
  intro i hi x hx y hy h₁ h₂ hc
  obtain ⟨e,he',γ,hγ,hx'⟩ := hf i hi x hx h₁
  obtain ⟨f,hf',δ,hδ,hy'⟩ := hf i hi y hy h₂
  rw [hc] at hx'
  exact he x hx y hy e he' f hf' _ (lattice.mul_mem (lattice.inv_mem hδ) hγ)
    (cancel_model hx' hy')
end
end Liouville.LocalSieve
