import Liouville.ReplicatePropagation
namespace Liouville.Replicate
open Finset
noncomputable section
open scoped Classical
variable {α β ι κ : Type} {R S : α → α → Prop} {A : Finset α} {K : ℕ}

variable {σ : Type} {P U : Finset β} {E : Finset ι}

theorem key_capacity (J : Finset κ) (sets : κ → Finset σ) (P : Finset β)
    (cap : κ → σ → ℕ) :
    (∑ j ∈ J, ∑ a ∈ sets j ×ˢ P ×ˢ P, cap j a.1) =
      P.card^2 * ∑ j ∈ J, ∑ x ∈ sets j, cap j x := by
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [sum_const,card_product,smul_eq_mul,sq]

theorem eligible_fibres {f : β × ι → σ} {r : β} {e : ι}
    {B : Finset α} (g : β × ι → α)
    (hs : ∀ s ∈ U, ∀ i ∈ E, f (s,i) = f (r,e) → g (s,i) ∈ B)
    (hi : ∀ s ∈ U, ∀ i ∈ E, ∀ t ∈ U, ∀ j ∈ E, f (s,i) = f (t,j) →
      g (s,i) = g (t,j) → s = t ∧ i = j) :
    (fibre U E f (f (r,e))).card ≤ B.card := by
  apply card_le_card_of_injOn g
  · rintro ⟨s,i⟩ h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact hs _ (mem_product.mp ha).1 _ (mem_product.mp ha).2 hb
  rintro ⟨s,i⟩ h ⟨t,j⟩ h' hg
  obtain ⟨ha,hb⟩ := mem_filter.mp h
  obtain ⟨hc,hd⟩ := mem_filter.mp h'
  have hx := hi _ (mem_product.mp ha).1 _ (mem_product.mp ha).2
    _ (mem_product.mp hc).1 _ (mem_product.mp hc).2 (hb.trans hd.symm) hg
  exact Prod.ext hx.1 hx.2

end
end Liouville.Replicate
