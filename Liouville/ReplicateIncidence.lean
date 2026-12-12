import Liouville.ReplicatePrune
namespace Liouville.Replicate
open Finset
noncomputable section
open scoped Classical
variable {α β ι κ : Type} {R S : α → α → Prop} {A : Finset α} {K : ℕ}

variable {E : Finset ι} {U : Finset β} {C : ℕ}

theorem incidence {L : ι → Finset α} (code : ι → α → β) (label : ι → α → κ)
    (allowed : β → Finset κ)
    (hc : ∀ e ∈ E, ∀ t ∈ L e, code e t ∈ U)
    (hl : ∀ e ∈ E, ∀ t ∈ L e, label e t ∈ allowed (code e t))
    (hs : ∀ b ∈ U, (allowed b).card ≤ C)
    (hi : ∀ e ∈ E, ∀ t ∈ L e, ∀ f ∈ E, ∀ u ∈ L f,
      code e t = code f u → label e t = label f u → e = f ∧ t = u) :
    ∑ e ∈ E, (L e).card ≤ U.card * C := by
  rw [← card_sigma]
  trans (U.sigma allowed).card
  · apply card_le_card_of_injOn (fun x => ⟨code x.1 x.2, label x.1 x.2⟩)
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sigma.mp hx
      exact mem_sigma.mpr ⟨hc _ h₁ _ h₂,hl _ h₁ _ h₂⟩
    rintro ⟨e,t⟩ he ⟨f,u⟩ hf h
    obtain ⟨ha,hb⟩ := mem_sigma.mp he
    obtain ⟨hd,hg⟩ := mem_sigma.mp hf
    obtain ⟨hx,hy⟩ := Sigma.mk.inj h
    obtain ⟨h₁,h₂⟩ := hi e ha t hb f hd u hg hx (eq_of_heq hy)
    rw [h₁,h₂]
  rw [card_sigma]
  simpa using sum_le_card_nsmul U _ C hs

def pairs (R : α → α → Prop) (A : Finset α) :=
  (A ×ˢ A).filter fun t => ¬R t.1 t.2

theorem losses_eq (A : Finset α) (R : α → α → Prop) :
    losses R A = (pairs R A).card := by
  simp only [losses,absent,pairs,card_filter,sum_product]

def neighborhoods (V : Finset α) (P : Finset β)
    (D : α × β → α × β → Prop) (r : β) :=
  ((V ×ˢ (V ×ˢ P)).filter fun z => D (z.1,r) z.2)

theorem neighborhoods_bound {V : Finset α} {P : Finset β} {D : α × β → α × β → Prop}
    {r : β} (h : ∀ y ∈ V, ∀ s ∈ P, (V.filter fun z => D (y,r) (z,s)).card ≤ C) :
    (neighborhoods V P D r).card ≤ C * (V.card*P.card) := by
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun t => (t.1,t.2.2))
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp ht).1
    exact mem_product.mpr ⟨ha,(mem_product.mp hb).2⟩
  rintro ⟨y,s⟩ hys
  apply le_trans _ (h y (mem_product.mp hys).1 s (mem_product.mp hys).2)
  apply card_le_card_of_injOn (fun t => t.2.1)
  · rintro ⟨y',z,s'⟩ ht
    obtain ⟨hh,he⟩ := mem_filter.mp ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact mem_filter.mpr ⟨(mem_product.mp (mem_product.mp (mem_filter.mp hh).1).2).1,
      (mem_filter.mp hh).2⟩
  rintro ⟨a,b,c⟩ ha ⟨d,e,f⟩ hd he
  have ht := (mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm
  simp only [Prod.mk.injEq] at ht
  exact Prod.ext ht.1 (Prod.ext he ht.2)

end
end Liouville.Replicate
