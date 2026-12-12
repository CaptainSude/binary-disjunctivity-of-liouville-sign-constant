import Liouville.ReplicateIncidence
namespace Liouville.Replicate
open Finset
noncomputable section
open scoped Classical
variable {α β ι κ : Type} {R S : α → α → Prop} {A : Finset α} {K : ℕ}

variable {E : Finset ι} {V : Finset α} {P : Finset β} {r : β} {C : ℕ}
  {B : ι → Finset (α × β)} {R₀ S₀ D : α × β → α × β → Prop}

/-- Target-side data for image sets B e at a fixed anchor prime.
R is the intermediate relation, D the displacement bound. -/
structure Frame (E : Finset ι) (V : Finset α) (P : Finset β) (r : β)
    (B : ι → Finset (α × β)) (R D : α × β → α × β → Prop) (C K : ℕ) where
  dst : ι → α
  p : ι → β
  q : ι → β
  rp : r ∈ P
  dst_mem : ∀ e ∈ E, dst e ∈ V
  q_mem : ∀ e ∈ E, q e ∈ P
  unique : ∀ e ∈ E, ∀ f ∈ E, dst e = dst f → p e = p f → q e = q f → e = f
  labels : α × β → α × β → Finset β
  sparse : ∀ y z, ¬ R y z → (labels y z).card ≤ K
  separated : ∀ y ∈ V, ∀ a ∈ P, ∀ b ∈ P, (V.filter fun z => D (y,a) (z,b)).card ≤ C
  root : ∀ e ∈ E, (dst e,r) ∈ B e
  inside : ∀ e ∈ E, B e ⊆ V ×ˢ P
  close : ∀ e ∈ E, ∀ y ∈ B e, ∀ z ∈ B e, D y z
  witness : ∀ e ∈ E, ∀ y ∈ B e, ∀ z ∈ B e, p e ∈ labels y z

namespace Frame
variable (F : Frame E V P r B R₀ D C K)

def row (e : ι) := (absent R₀ (B e) (F.dst e,r)).card

theorem row_total : ∑ e ∈ E, F.row e ≤ C*K*V.card*P.card^2 := by
  let A := neighborhoods V P D r
  let L (z : α × (α × β)) :=
    if R₀ (z.1,r) z.2 then ∅ else F.labels (z.1,r) z.2 ×ˢ P
  have h : A.card ≤ C * (V.card * P.card) :=
    neighborhoods_bound (fun y hy => F.separated y hy _ F.rp)
  unfold row
  trans A.card * (K*P.card)
  · apply incidence (fun e t => (F.dst e,t)) (fun e _ => (F.p e,F.q e)) L
    · intro e he t ht
      have hb := (mem_filter.mp ht).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨F.dst_mem e he,F.inside e he hb⟩,
        F.close e he _ (F.root e he) t hb⟩
    · intro e he t ht
      obtain ⟨hb,hn⟩ := mem_filter.mp ht
      simp only [L,if_neg hn,mem_product]
      exact ⟨F.witness e he _ (F.root e he) t hb,F.q_mem e he⟩
    · intro z _
      unfold L
      split
      · simp
      rename_i hn
      rw [card_product]
      exact Nat.mul_le_mul_right _ (F.sparse _ _ hn)
    intro e he t _ f hf u _ h₁ h₂
    exact ⟨F.unique _ he _ hf (Prod.mk.inj h₁).1 (Prod.mk.inj h₂).1 (Prod.mk.inj h₂).2,
      (Prod.mk.inj h₁).2⟩
  exact (Nat.mul_le_mul_right _ h).trans (le_of_eq (by ring))

end Frame

end
end Liouville.Replicate
