import Liouville.LaunchBase

namespace Liouville.Launch
open Finset Collision
noncomputable section
open scoped Classical

variable {S : Finset Pair} {R : Pair → Pair → Prop} {k : ℕ}

/-- A quarter of the vertices must have out-degree at least |S|/(8k).
Apply the sparse-set bound to the remaining vertices. -/
theorem dense_linear (hk : 0 < k) (hs : 2*k ≤ S.card)
    (hl : ∀ t ⊆ S, t.card = k+1 → ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ R i j) :
    S.card^2 ≤ 32*k*((S ×ˢ S).filter fun e => R e.1 e.2).card := by
  let m := S.card / (8*k)
  let L := S.filter fun x => (S.filter (R x)).card ≤ m
  let T := S \ L
  have hL : L ⊆ S := filter_subset _ _
  have hdeg (x) (hx : x ∈ L) : (L.filter (R x)).card ≤ m :=
    (card_le_card (filter_subset_filter _ hL)).trans (mem_filter.mp hx).2
  have hlow := LocalSieve.sparse (k := k) hdeg fun t ht => hl t (ht.trans hL)
  have hsize : S.card ≤ 4*T.card := by
    have hm : 8*k*m ≤ S.card := Nat.mul_div_le _ _
    have hc : T.card + L.card = S.card := card_sdiff_add_card_eq_card hL
    linarith only [hm,hc,hlow,hs]
  have hsize' : S.card ≤ 8*k*(m+1) :=
    (Nat.lt_mul_div_succ S.card (by positivity : 0 < 8*k)).le
  have hbig (x) (hx : x ∈ T) : m+1 ≤ (S.filter (R x)).card := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge fun he => hn (mem_filter.mpr ⟨hx,he⟩)
  have hcount : T.card*(m+1) ≤ ((S ×ˢ S).filter fun e => R e.1 e.2).card := by
    calc
      _ = ∑ _x ∈ T, (m+1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ T, (S.filter (R x)).card := sum_le_sum hbig
      _ ≤ ∑ x ∈ S, (S.filter (R x)).card :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
      _ = _ := by simp only [card_filter,sum_product]
  calc
    _ ≤ 4*T.card * (8*k*(m+1)) := by rw [sq]; exact Nat.mul_le_mul hsize hsize'
    _ = 32*k*(T.card*(m+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcount

theorem dense (hk : 0 < k) (hs : 2*k ≤ S.card)
    (hl : ∀ t ⊆ S, t.card = k+1 → ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ R i j) :
    S.card^2 ≤ (16*k)^2*((S ×ˢ S).filter fun e => R e.1 e.2).card := by
  apply (dense_linear hk hs hl).trans
  exact Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left k hk])

end
end Liouville.Launch
