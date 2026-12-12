import Liouville.ReplicateFrame
namespace Liouville.Replicate
open Finset
noncomputable section
open scoped Classical
variable {α β ι κ : Type} {R S : α → α → Prop} {A : Finset α} {K : ℕ}

variable {E : Finset ι} {V : Finset α} {P : Finset β} {r : β} {C : ℕ}
  {B : ι → Finset (α × β)} {R₀ S₀ D : α × β → α × β → Prop}

namespace Frame
variable (F : Frame E V P r B R₀ D C K)

include F in
theorem pair_total : ∑ e ∈ E, losses R₀ (B e) ≤ C^2*K*V.card*P.card^3 := by
  let J := fun a : β => (neighborhoods V P D a).image (fun t => ((t.1,a), t.2))
  let A := P.biUnion J
  let L (z : (α × β) × (α × β)) :=
    if R₀ z.1 z.2 then ∅ else
      (F.labels z.1 z.2) ×ˢ P ×ˢ (V.filter fun y => D z.1 (y,r))
  have h : A.card ≤ P.card*(C * (V.card * P.card)) := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro a ha
    exact card_image_le.trans (neighborhoods_bound (fun y hy => F.separated y hy _ ha))
  simp_rw [losses_eq]
  trans A.card * (K*(P.card*C))
  · apply incidence (fun _ t => t) (fun e _ => (F.p e,F.q e,F.dst e)) L
    · intro e he t ht
      obtain ⟨ht',_⟩ := mem_filter.mp ht
      obtain ⟨h₁,h₂⟩ := mem_product.mp ht'
      obtain ⟨hv,hp⟩ := mem_product.mp (F.inside e he h₁)
      exact mem_biUnion.mpr ⟨t.1.2,hp,mem_image.mpr ⟨(t.1.1,t.2),
        mem_filter.mpr ⟨mem_product.mpr ⟨hv,F.inside e he h₂⟩,
          F.close e he _ h₁ _ h₂⟩,rfl⟩⟩
    · intro e he t ht
      obtain ⟨ht',hn⟩ := mem_filter.mp ht
      obtain ⟨h₁,h₂⟩ := mem_product.mp ht'
      simp only [L,if_neg hn,mem_product,mem_filter]
      exact ⟨F.witness e he _ h₁ _ h₂,F.q_mem e he,F.dst_mem e he,
        F.close e he _ h₁ _ (F.root e he)⟩
    · intro z hz
      obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      have hv := (mem_product.mp (mem_filter.mp ht).1).1
      unfold L
      split
      · simp
      rename_i hn
      rw [card_product,card_product]
      exact Nat.mul_le_mul (F.sparse _ _ hn)
        (Nat.mul_le_mul_left _ (F.separated _ hv a ha r F.rp))
    intro e he t _ f hf u _ h₁ h₂
    simp only [Prod.mk.injEq] at h₂
    obtain ⟨hp,hq,hd⟩ := h₂
    exact ⟨F.unique _ he _ hf hd hp hq,h₁⟩
  exact (Nat.mul_le_mul_right _ h).trans (le_of_eq (by ring))
end Frame

end
end Liouville.Replicate
