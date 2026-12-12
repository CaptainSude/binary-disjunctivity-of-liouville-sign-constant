import Liouville.LocalCover
namespace Liouville.LocalSieve
open Finset
open scoped Classical
variable {ι : Type}
noncomputable section

variable {κ : Type}

theorem large_class {s : Finset ι} {R : ι → ι → Prop} {k : ℕ} (hs : k < s.card)
    (hl : ∀ t ⊆ s, t.card = k+1 → linked R t)
    (C : Finset κ) (color : ι → ι → κ) (hc : ∀ i ∈ s, ∀ j ∈ s, R i j → color i j ∈ C) :
    ∃ i ∈ s, ∃ c ∈ C, ∃ u ⊆ s, s.card ≤ 3*k*C.card*u.card ∧
      ∀ j ∈ u, R i j ∧ color i j = c := by
  obtain ⟨i,hi,hm⟩ := exists_max_image s (fun x => (s.filter (R x)).card)
    (card_pos.mp (Nat.zero_le k |>.trans_lt hs))
  let v := s.filter (R i)
  have hb : s.card ≤ k*(2*v.card+1) := sparse hm hl
  have hv : 0 < v.card := by
    by_contra! h
    rw [show v.card = 0 by omega] at hb
    simp at hb
    omega
  have ht (j) (hj : j ∈ v) : color i j ∈ C :=
    hc i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  obtain ⟨j,hj⟩ := card_pos.mp hv
  obtain ⟨c,hc',hu⟩ := exists_max_image C (fun a => (v.filter fun x => color i x = a).card)
    ⟨_,ht j hj⟩
  let u := v.filter fun x => color i x = c
  have hq : v.card ≤ u.card*C.card := card_le_mul_card_image_of_maps_to ht _ hu
  refine ⟨i,hi,c,hc',u,(filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · calc
      _ ≤ k*(2*v.card+1) := hb
      _ ≤ k*(3*(u.card*C.card)) := Nat.mul_le_mul_left k (by omega)
      _ = _ := by ring
  intro x hx
  exact ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩

theorem dense {s : Finset ι} {R : ι → ι → Prop} {k : ℕ} (hs : k < s.card)
    (hl : ∀ t ⊆ s, t.card = k+1 → linked R t)
    (C : Finset κ) (color : ι → ι → κ) (hc : ∀ i ∈ s, ∀ j ∈ s, R i j → color i j ∈ C)
    (edges : Finset (ι × ι))
    (he : ∀ i ∈ s, ∀ j ∈ s, ∀ l ∈ s, R i j → R i l → color i j = color i l → (j,l) ∈ edges) :
    s.card^2 ≤ (3*k*C.card)^2*edges.card := by
  obtain ⟨i,hi,c,_,u,hu,hb,ht⟩ := large_class hs hl C color hc
  have hsub : u ×ˢ u ⊆ edges := by
    rintro ⟨j,l⟩ h
    obtain ⟨hj,hl'⟩ := mem_product.mp h
    exact he i hi j (hu hj) l (hu hl') (ht j hj).1 (ht l hl').1
      ((ht j hj).2.trans (ht l hl').2.symm)
  have hcard := card_le_card hsub
  rw [card_product,← sq] at hcard
  apply (Nat.pow_le_pow_left hb 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ hcard
end
end Liouville.LocalSieve
