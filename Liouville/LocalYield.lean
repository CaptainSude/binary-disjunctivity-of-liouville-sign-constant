import Liouville.LocalPairs
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section
variable {A : Mesh} {G : Graph A} {η δ : ℝ} {D : Packet A.S η} {k m j : ℕ}

def Witness (G : Graph A) (D : Packet A.S η) (k m j : ℕ) :=
  ∃ (R : Pair → Pair → Prop) (color : Pair → Pair → Fin m),
    (∀ t ⊆ cell G D j, t.card = k+1 → Test R t) ∧
    ∀ i ∈ cell G D j, ∀ x ∈ cell G D j, ∀ y ∈ cell G D j,
      R i x → R i y → color i x = color i y → (x.1,y.1) ∈ G.edges (y.2,x.2)

theorem Witness.count (h : Witness G D k m j) (hs : k < (cell G D j).card) :
    (G.hits (retained G D) j:ℝ)^2 ≤ (3*(k:ℝ)*m)^2*G.edgeCount j := by
  obtain ⟨R,color,ht,he⟩ := h
  have hh := dense (R := R) hs (fun t hu hc => (ht t hu hc).link)
    univ color (fun _ _ _ _ _ => mem_univ _) (logs G j)
    (fun i hi x hx y hy hr hs' heq => log_edge G hx hy (he i hi x hx y hy hr hs' heq))
  rw [card_univ,Fintype.card_fin] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left (logs_le G j) (sq_nonneg (3*(k:ℝ)*m)))
  exact_mod_cast hh

def rate (η δ : ℝ) (k m : ℕ) := ((η/16*δ)/804)^2/(3*(k:ℝ)*m)^2

def Cells (G : Graph A) (η δ : ℝ) (k m : ℕ) :=
  ∃ D : Packet A.S η, G.band = D.chosen ∧ δ*A.Y ≤ A.S.card ∧
    (k:ℝ) < (η/16*δ)/804*G.band.card ∧
    ∃ bad : Finset ℕ, (bad.card:ℝ) ≤ (η/16*δ)*A.Y/4 ∧
      ∀ j ∈ Graph.bins A, j ∉ bad → (η/16*δ)/804*G.band.card ≤ G.hits (retained G D) j →
        Witness G D k m j

theorem Cells.output (h : Cells G η δ k m) (hk : 0 < k) (hm : 0 < m)
    (he : 0 < η) (hd : 0 < δ) : LocalOutput G η δ (rate η δ k m) := by
  obtain ⟨D,hg,hs,hl,bad,hb,ht⟩ := h
  refine ⟨D,hg,hs,bad,hb,?_⟩
  intro j hj hn hu
  have hc : k < (cell G D j).card := Nat.cast_lt (α := ℝ) |>.mp (hl.trans_le hu)
  have hw := (pow_le_pow_left₀ (by positivity) hu 2).trans ((ht j hj hn hu).count hc)
  rw [mul_pow] at hw
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (G.edgeCount j)]
  exact hw
end
end Liouville.LocalSieve
