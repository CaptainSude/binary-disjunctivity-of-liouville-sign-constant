import Liouville.TowerGraph
namespace Liouville.Replicate
open Finset
noncomputable section
open scoped Classical
variable {α β ι κ : Type} {R S : α → α → Prop} {A : Finset α} {K : ℕ}

def absent (R : α → α → Prop) (A : Finset α) (x : α) :=
  A.filter fun y => ¬ R x y

def losses (R : α → α → Prop) (A : Finset α) :=
  ∑ x ∈ A, (absent R A x).card

def Close (K : ℕ) (R S : α → α → Prop) :=
  ∀ x y, ∀ Z : Finset α, K ≤ Z.card → (∀ z ∈ Z, R x z ∧ R y z) → S x y

def retained (R : α → α → Prop) (A : Finset α) :=
  A.filter fun x => 4*(absent R A x).card ≤ A.card

theorem charge {B : Finset α} (f : α → ℕ) (h : B ⊆ A)
    (hc : ∀ x ∈ B, K ≤ f x) : B.card * K ≤ ∑ x ∈ A, f x := by
  rw [← sum_const_nat (s:=B) (f:=fun _ => K) (fun _ _ => rfl)]
  exact (sum_le_sum hc).trans (sum_le_sum_of_subset_of_nonneg h (by intros; omega))

theorem retained_card (ha : 0 < A.card) (h : 8*losses R A ≤ A.card^2) :
    A.card ≤ 2*(retained R A).card := by
  have hb : retained R A ⊆ A := filter_subset _ _
  have hc : (A \ retained R A).card * A.card ≤ 4*losses R A := by
    unfold losses
    rw [mul_sum]
    apply charge _ sdiff_subset
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact le_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩))
  have ht : 2*(A \ retained R A).card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [mul_assoc,← sq]
    omega
  have := card_sdiff_add_card_eq_card hb
  omega

theorem retained_close (hk : 2*K ≤ A.card) (hc : Close K R S)
    {x y : α} (hx : x ∈ retained R A) (hy : y ∈ retained R A) : S x y := by
  let D := absent R A x ∪ absent R A y
  have hd : D ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  apply hc x y (A \ D)
  · have hh : D.card ≤ (absent R A x).card + (absent R A y).card := card_union_le _ _
    have := card_sdiff_add_card_eq_card hd
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  intro z hz
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
  exact ⟨Classical.byContradiction (fun h => hb (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))),
    Classical.byContradiction (fun h => hb (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)))⟩

theorem prune {x : α} (hx : x ∈ A) (hk : 2*K ≤ A.card) (hc : Close K R S)
    (h₁ : 4*(absent R A x).card ≤ A.card) (h₂ : 8*losses R A ≤ A.card^2) :
    ∃ B ⊆ A, x ∈ B ∧ A.card ≤ 2*B.card ∧ ∀ y ∈ B, ∀ z ∈ B, S y z :=
  ⟨retained R A,filter_subset _ _,mem_filter.mpr ⟨hx,h₁⟩,
    retained_card (card_pos.mpr ⟨x,hx⟩) h₂,fun _ hy _ hz => retained_close hk hc hy hz⟩

end
end Liouville.Replicate
