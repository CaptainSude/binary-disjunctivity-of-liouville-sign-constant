import Liouville.ClusterPackLocal
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

def Covers (C Q : Finset (Finset α)) :=
  ∀ A ∈ C, ∀ x ∈ A, ∃ B ∈ Q, x ∈ B ∧ A.card ≤ B.card

theorem assign (hd : Dominates k C P) :
    ∃ f : α → Finset α, ∀ A ∈ C, ∀ x ∈ A,
      f x ∈ P ∧ x ∈ shell C k (f x) ∧ A.card ≤ (f x).card := by
  have h (x : α) : ∃ B, ∀ A ∈ C, x ∈ A → B ∈ P ∧ x ∈ shell C k B ∧ A.card ≤ B.card := by
    by_cases hn : (C.filter fun A => x ∈ A).Nonempty
    · obtain ⟨A,ha,hm⟩ := exists_max_image _ card hn
      obtain ⟨hA,hx⟩ := mem_filter.mp ha
      obtain ⟨B,hb,hl,ht⟩ := hd A hA
      exact ⟨B,fun D hD hx' => ⟨hb,inside hA ht hx,
        (hm D (mem_filter.mpr ⟨hD,hx'⟩)).trans hl⟩⟩
    exact ⟨∅,fun A hA hx => (hn ⟨A,mem_filter.mpr ⟨hA,hx⟩⟩).elim⟩
  choose f hf using h
  exact ⟨f,fun A hA x => hf x A hA⟩

theorem cover (h : Control P (shell C k) T V k u N) (hd : Dominates k C P) :
    ∃ Q : Finset (Finset α), Covers C Q ∧ mass Q ≤ 3*V.card ∧
      ∀ A ∈ Q, A ⊆ V ∧ u ≤ A.card ∧ Clique T A := by
  obtain ⟨f,hf⟩ := assign hd
  let part := fun A => (shell C k A).filter fun x => f x = A
  let D := fun A => A ∪ part A
  have hs (A) (ha : A ∈ P) : D A ⊆ shell C k A :=
    union_subset (h.incl A ha) (filter_subset _ _)
  have he (A) : A ⊆ D A := subset_union_left
  refine ⟨P.image D,?_,?_,?_⟩
  · intro A hA x hx
    obtain ⟨hB,hx',hb⟩ := hf A hA x hx
    exact ⟨D (f x),mem_image_of_mem _ hB,mem_union_right _ (mem_filter.mpr ⟨hx',rfl⟩),
      hb.trans (card_le_card (he _))⟩
  · have hp : (P : Set (Finset α)).PairwiseDisjoint part := by
      intro A _ B _ hab
      apply disjoint_left.mpr
      intro x hx hy
      exact hab (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2)
    have hu : P.biUnion part ⊆ V := by
      intro x hx
      obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
      exact h.stay A hA (mem_filter.mp hx).1
    unfold mass
    apply (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans
    apply (sum_le_sum (fun A _ => card_union_le A (part A))).trans
    rw [sum_add_distrib,← card_biUnion hp]
    exact (Nat.add_le_add h.total (card_le_card hu)).trans (by omega)
  intro A hA
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
  refine ⟨(hs B hB).trans (h.stay B hB),(h.large B hB).trans (card_le_card (he _)),?_⟩
  exact fun x hx y hy => h.prop _ hB x (hs B hB hx) y (hs B hB hy)

end
end Liouville.ClusterPack
