import Liouville.ReplicateStage
namespace Liouville.Replicate
open Finset
noncomputable section
open scoped Classical
variable {α β ι κ : Type} {R S : α → α → Prop} {A : Finset α} {K : ℕ}

variable {E : Finset ι} {U : Finset β}

def fibre (U : Finset β) (E : Finset ι) (f : β × ι → α) (u : α) :=
  (U ×ˢ E).filter fun t => f t = u

def sparse (U : Finset β) (E : Finset ι) (f : β × ι → α) (cap : α → ℕ)
    (n : ℕ) (r : β) :=
  E.filter fun e => n*(fibre U E f (f (r,e))).card < cap (f (r,e))

theorem sparse_budget (f : β × ι → α) (cap : α → ℕ)
    (n : ℕ) (h : ∀ r ∈ U, ∀ e ∈ E, f (r,e) ∈ A) :
    n * (∑ r ∈ U, (sparse U E f cap n r).card) ≤ ∑ a ∈ A, cap a := by
  let low := fun a => n*(fibre U E f a).card < cap a
  let L := (U ×ˢ E).filter fun t => low (f t)
  have hl : ∑ r ∈ U, (sparse U E f cap n r).card = L.card := by
    simp only [sparse,L,low,card_filter,sum_product]
  rw [hl,card_eq_sum_card_fiberwise (f:=f) (t:=A) (by
    intro x hx
    obtain ⟨hr,he⟩ := mem_product.mp (mem_filter.mp hx).1
    exact h x.1 hr x.2 he),mul_sum]
  apply sum_le_sum
  intro u _
  by_cases hu : low u
  · apply le_trans _ (le_of_lt hu)
    apply Nat.mul_le_mul_left
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have he : L.filter (fun x => f x = u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact hu (hb ▸ (mem_filter.mp ha).2)
  simp [he]

theorem choose_budget (U : Finset β) (hu : U.Nonempty)
    (bad : β → Finset ι) (n C : ℕ)
    (hh : n * (∑ r ∈ U, (bad r).card) ≤ C) :
    ∃ r ∈ U, n*U.card*(bad r).card ≤ C := by
  obtain ⟨r,hr,h⟩ := exists_min_image U (fun t => (bad t).card) hu
  refine ⟨r,hr,?_⟩
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left n (charge _ (Subset.refl U) h)).trans hh

theorem both_directions (E D : Finset ι) (rev : ι → ι)
    (he : ∀ e ∈ E, rev e ∈ E) (hi : ∀ e ∈ E, rev (rev e) = e) :
    ∃ Q ⊆ E, (E \ Q).card ≤ 2*D.card ∧ (∀ e ∈ Q, e ∉ D) ∧ (∀ e ∈ Q, rev e ∈ Q) := by
  let Q := E.filter (fun e => e ∉ D ∧ rev e ∉ D)
  refine ⟨Q,filter_subset _ _,?_,fun e h => (mem_filter.mp h).2.1,?_⟩
  · have h : E \ Q ⊆ D ∪ D.image rev := by
      intro e h
      obtain ⟨he',hn⟩ := mem_sdiff.mp h
      by_cases hd : e ∈ D
      · exact mem_union_left _ hd
      have ht : rev e ∈ D := Classical.byContradiction fun hw =>
        hn (mem_filter.mpr ⟨he',hd,hw⟩)
      exact mem_union_right _ (mem_image.mpr ⟨_,ht,hi _ he'⟩)
    apply (card_le_card h).trans
    apply (card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add_left card_image_le _
  intro e h
  obtain ⟨he',hd,ht⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨he _ he',ht,by rwa [hi _ he']⟩

end
end Liouville.Replicate
