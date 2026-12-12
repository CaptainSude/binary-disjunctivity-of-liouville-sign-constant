import Liouville.ShiftSupply
namespace Liouville.Collision.Graph
open Finset
noncomputable section

variable {A : Mesh} (G : Graph A)

/-- A first endpoint together with the other prime determines an edge
in a fixed bin. The second endpoint is unique by the spacing of positions. -/
theorem edgeCount_le_hits {W : Finset Pair} {j : ℕ}
    (hw : ∀ a ∈ A.S ×ˢ G.band, G.index a = j → a ∈ W) :
    G.edgeCount j ≤ (G.hits W j:ℝ)*G.band.card := by
  let T (k : Pair) := (G.edges k).filter fun e => G.index (e.1,k.2) = j
  let S := (G.band ×ˢ G.band).sigma (α:=fun _ => Pair) T
  let U := W.filter fun a => G.index a = j
  have dest (k e : Pair) (hk : k ∈ G.band ×ˢ G.band) (he : e ∈ T k) :
      (e.2,k.1) ∈ A.S ×ˢ G.band ∧ G.index (e.2,k.1) = j := by
    obtain ⟨he,hj⟩ := mem_filter.mp he
    exact ⟨mem_product.mpr ⟨(G.endpoints k hk e he).2,(mem_product.mp hk).1⟩,
      (G.aligned k hk e he).symm.trans hj⟩
  have hc : S.card ≤ (U ×ˢ G.band).card := by
    apply card_le_card_of_injOn (fun z => ((z.2.1,z.1.2),z.1.1))
    · rintro ⟨k,e⟩ h
      obtain ⟨hk,he⟩ := mem_sigma.mp h
      obtain ⟨he,hj⟩ := mem_filter.mp he
      have hs : (e.1,k.2) ∈ A.S ×ˢ G.band :=
        mem_product.mpr ⟨(G.endpoints k hk e he).1,(mem_product.mp hk).2⟩
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hw _ hs hj,hj⟩,(mem_product.mp hk).1⟩
    rintro ⟨k,e⟩ h ⟨l,f⟩ h' heq
    obtain ⟨hk,he⟩ := mem_sigma.mp h
    obtain ⟨hl,hf⟩ := mem_sigma.mp h'
    obtain ⟨hu,hv⟩ := dest k e hk he
    obtain ⟨hw',hx⟩ := dest l f hl hf
    obtain ⟨hs,h₁⟩ := Prod.mk.inj heq
    obtain ⟨ha,h₂⟩ := Prod.mk.inj hs
    have hb : (e.2,k.1) = (f.2,l.1) := G.index_unique hu hw' (hv.trans hx.symm) h₁
    exact Sigma.ext (Prod.ext h₁ h₂) (heq_of_eq (Prod.ext ha (Prod.mk.inj hb).1))
  change ((G.band ×ˢ G.band).sigma T).card ≤ (U ×ˢ G.band).card at hc
  rw [card_sigma,card_product] at hc
  unfold edgeCount
  rw [← Nat.cast_sum,← Nat.cast_mul]
  exact Nat.cast_le.mpr hc

/-- All pairs whose bin supports at least the indicated fraction of
the maximum possible number of edges. -/
def densePairs (κ : ℝ) :=
  (A.S ×ˢ G.band).filter fun a => κ*(G.band.card:ℝ)^2 ≤ G.edgeCount (G.index a)

theorem densePairs_bound {κ : ℝ} (hκ : 0 ≤ κ) :
    G.totalEdges ≤ ((G.densePairs κ).card:ℝ)*G.band.card +
      (bins A).card * (κ*(G.band.card:ℝ)^2) := by
  have hw : G.densePairs κ ⊆ A.S ×ˢ G.band := filter_subset _ _
  have hh (j : ℕ) (_ : j ∈ bins A) :
      G.edgeCount j ≤ (G.hits (G.densePairs κ) j:ℝ)*G.band.card + κ*(G.band.card:ℝ)^2 := by
    rcases le_total (κ*(G.band.card:ℝ)^2) (G.edgeCount j) with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply G.edgeCount_le_hits
      intro a ha hj
      exact mem_filter.mpr ⟨ha,by rwa [hj]⟩
    exact le_add_of_nonneg_of_le (by positivity) h
  have ht := sum_le_sum hh
  rwa [G.count_sum,sum_add_distrib,← sum_mul,G.hits_sum hw,sum_const,nsmul_eq_mul] at ht

/-- A global density bound on the lifted graph suffices for the supply
used by the overlap estimate. Retain all pairs in dense bins. -/
theorem supply_of_density {δ : ℝ} (hd : 0 < δ) (hy : 1 ≤ A.Y)
    (he : δ*A.Y*(G.band.card:ℝ)^2 ≤ G.totalEdges) :
    G.Supply (δ/2) (δ/402) := by
  have hp : 0 < (G.band.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr G.populated)
  have hY := A.positive
  refine ⟨G.densePairs (δ/402),∅,filter_subset _ _,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    have hu := G.densePairs_bound (κ:=δ/402) (by positivity)
    linarith only [he,hu,mul_le_mul_of_nonneg_right (bins_card hy)
      (show 0 ≤ δ/402*(G.band.card:ℝ)^2 by positivity)]
  · rw [card_empty,Nat.cast_zero]
    positivity
  intro j _ _ ht
  have hh : 0 < (G.hits (G.densePairs (δ/402)) j:ℝ) := lt_of_lt_of_le (by positivity) ht
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hh)
  obtain ⟨hw,hj⟩ := mem_filter.mp ha
  rw [← hj]
  exact (mem_filter.mp hw).2

end
end Liouville.Collision.Graph
