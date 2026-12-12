import Liouville.LocalPullback
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section
variable {S H : Type} [Group S] [Group H]

variable {A : Mesh} {G : Graph A} {η : ℝ} {D : Packet A.S η} {k m j : ℕ}

def Geometry (G : Graph A) (D : Packet A.S η) (k m j : ℕ) (H : Type) [Group H] :=
  ∃ (M : Models H m) (path : Pair → ℝ → H),
    (∀ t ⊆ cell G D j, t.card = k+1 →
      ∃ (S : Type) (_ : Group S) (p : Pair → S →* H) (u : ℝ → S) (e r : Pair → ℝ → H),
        M.Chart path t p u e r ∧ Comparison p t) ∧
    ∀ x ∈ cell G D j, ∀ y ∈ cell G D j, ∀ e ∈ M.small, ∀ f ∈ M.small, ∀ γ ∈ M.lattice,
      path x = (e*f⁻¹)*path y*γ → (x.1,y.1) ∈ G.edges (y.2,x.2)

theorem Geometry.factors (h : Geometry G D k m j H) (hm : 0 < m) :
    Factors G D k m j (ℝ → H) := by
  obtain ⟨M,path,hc,he⟩ := h
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hu (i j : Pair) (hij : M.Rel path i j) :
      ∃ c : Fin m, ∃ e ∈ M.small, ∃ γ ∈ M.lattice, path j = e * M.model path i c * γ := hij
  choose! color hf using hu
  refine ⟨path,M.model path,M.small,M.lattice,M.Rel path,color,?_,fun i _ x _ => hf i x,he⟩
  intro t ht hk
  obtain ⟨S,I,p,u,e,r,hg,ha⟩ := hc t ht hk
  exact hg.test ha.test

def GeoCells (G : Graph A) (η δ : ℝ) (k m : ℕ) :=
  ∃ D : Packet A.S η, G.band = D.chosen ∧ δ*A.Y ≤ A.S.card ∧
    (k:ℝ) < (η/16*δ)/804*G.band.card ∧
    ∃ bad : Finset ℕ, (bad.card:ℝ) ≤ (η/16*δ)*A.Y/4 ∧
      ∀ j ∈ Graph.bins A, j ∉ bad → (η/16*δ)/804*G.band.card ≤ G.hits (retained G D) j →
        ∃ (H : Type) (_ : Group H), Geometry G D k m j H

theorem GeoCells.cells {δ : ℝ} (h : GeoCells G η δ k m) (hm : 0 < m) :
    Cells G η δ k m := by
  obtain ⟨D,hg,hs,hl,bad,hb,ht⟩ := h
  refine ⟨D,hg,hs,hl,bad,hb,?_⟩
  intro j hj hn hu
  obtain ⟨H,I,hc⟩ := ht j hj hn hu
  exact (hc.factors hm).witness
end
end Liouville.LocalSieve
