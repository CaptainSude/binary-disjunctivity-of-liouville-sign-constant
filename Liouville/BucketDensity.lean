import Liouville.BucketCount
namespace Liouville.Collision.Graph
open Finset
noncomputable section

variable {A : Mesh} (G : Graph A)

/-- The lower bound on the original list of pairs and the local
sieve's output on each sufficiently populated nonexceptional bin. -/
def Supply (ρ κ : ℝ) :=
  ∃ (W : Finset Pair) (bad : Finset ℕ), W ⊆ A.S ×ˢ G.band ∧
    ρ*A.Y*G.band.card ≤ W.card ∧ (bad.card:ℝ) ≤ ρ*A.Y/4 ∧
    ∀ j ∈ bins A, j ∉ bad → ρ/804*G.band.card ≤ G.hits W j →
      κ*(G.band.card:ℝ)^2 ≤ G.edgeCount j

theorem density {ρ κ : ℝ} (hr : 0 < ρ) (hk : 0 < κ) (hy : 1 ≤ A.Y)
    (h : G.Supply ρ κ) :
    ρ*κ/2 * A.Y * (G.band.card:ℝ)^2 ≤ G.totalEdges := by
  obtain ⟨W,bad,hw,hh,hb,hl⟩ := h
  let M := (G.band.card:ℝ)
  have hm : 0 < M := Nat.cast_pos.mpr (card_pos.mpr G.populated)
  have hp (j) (hj : j ∈ bins A) :
      κ*M*(G.hits W j) ≤ G.edgeCount j + κ*M^2*(if j ∈ bad then (1:ℝ) else 0) +
        ρ/804*κ*M^2 := by
    have hn : 0 ≤ G.edgeCount j := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hu : κ*M*(G.hits W j) ≤ κ*M^2 := by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.hits_le hw j)) (by positivity)
    have hz : 0 ≤ ρ/804*κ*M^2 := by positivity
    split
    · linarith
    next hj' =>
      rcases le_total (ρ/804*M) (G.hits W j:ℝ) with h₁|h₁
      · have he : κ*M^2 ≤ G.edgeCount j := hl j hj hj' h₁
        linarith
      linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ κ*M),hn]
  have ht := sum_le_sum hp
  rw [← mul_sum,G.hits_sum hw,sum_add_distrib,sum_add_distrib,G.count_sum,
    ← mul_sum,sum_boole,sum_const,nsmul_eq_mul] at ht
  have hi : (((bins A).filter fun j => j ∈ bad).card:ℝ) ≤ ρ*A.Y/4 :=
    (Nat.cast_le.mpr (card_le_card (by
      intro j hj
      exact (mem_filter.mp hj).2 : ((bins A).filter fun j => j ∈ bad) ⊆ bad))).trans hb
  change ρ*A.Y*M ≤ _ at hh
  change ρ*κ/2*A.Y*M^2 ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ κ*M),
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ κ*M^2),
    mul_le_mul_of_nonneg_right (bins_card hy) (by positivity : 0 ≤ ρ/804*κ*M^2)]

end
end Liouville.Collision.Graph
