import Liouville.SieveBridge
namespace Liouville.Spectrum
open Finset
noncomputable section

def den (k : ℤ) : ℝ := k.natAbs + (1:ℝ)
def decay (k : ℤ) := 1/(den k)^2

theorem den_pos (k : ℤ) : 0 < den k := by unfold den; positivity

theorem series_nat (S : Finset ℕ) (N : ℕ) (h : ∀ n ∈ S, N ≤ n) :
    ∑ n ∈ S, 1/((n:ℝ)+1)^2 ≤ 2/((N:ℝ)+1) := by
  let f := fun n : ℕ => 2/((n:ℝ)+1)
  have hb (i : ℕ) : 1/((i:ℝ)+1)^2 ≤ f i - f (i+1) := by
    unfold f
    push_cast
    field_simp
    linarith
  let m := S.sup id + N + 1
  have hs : S ⊆ Ico N m := by
    intro i hi
    have hu : i ≤ S.sup id := le_sup (f := id) hi
    exact mem_Ico.mpr ⟨h i hi,by unfold m; omega⟩
  apply (sum_le_sum (s := S) fun i _ => hb i).trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs fun i _ _ =>
    (by positivity : (0:ℝ) ≤ 1/((i:ℝ)+1)^2).trans (hb i))
  have he := sum_Ico_sub f (show N ≤ m by unfold m; omega)
  rw [sum_sub_distrib] at he ⊢
  change _ ≤ f N
  linarith only [he,show 0 ≤ f m by unfold f; positivity]

theorem series_int (S : Finset ℤ) (N : ℕ) (h : ∀ k ∈ S, N ≤ k.natAbs) :
    ∑ k ∈ S, decay k ≤ 4/((N:ℝ)+1) := by
  have half (T : Finset ℤ) (ht : T ⊆ S) (hi : Set.InjOn Int.natAbs T) :
      ∑ k ∈ T, decay k ≤ 2/((N:ℝ)+1) := by
    have hu := series_nat (T.image Int.natAbs) N (by
      intro n hn
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
      exact h k (ht hk))
    rw [sum_image hi] at hu
    exact hu
  rw [← sum_filter_add_sum_filter_not S (fun n => 0 ≤ n)]
  have hl := half _ (filter_subset (fun n => 0 ≤ n) S) (by
    intro a ha b hb hab
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega)
  have hr := half _ (filter_subset (fun n => ¬ 0 ≤ n) S) (by
    intro a ha b hb hab
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega)
  exact (add_le_add hl hr).trans (le_of_eq (by ring))

end
end Liouville.Spectrum
