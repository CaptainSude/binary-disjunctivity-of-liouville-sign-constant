import Liouville.DirectError
namespace Liouville.Interval
open Fit Finset
noncomputable section
variable {d L : ℕ} {g a b : Row} {ε C : ℝ}

def ramp (L c : ℕ) (δ : ℝ) (t : ℕ) :=
  min 1 (((t+1-c:ℕ):ℝ)/(δ*L))

def soften (L c : ℕ) (δ : ℝ) (a b : Row) : Row :=
  fun t => (1-ramp L c δ t)*a t + ramp L c δ t*b (t-c)

def cutWidth (ε : ℝ) := (ε/2)^2/4

theorem soft_error {δ : ℝ} (hd : 0 < δ) (c t : ℕ) (ht : t < L)
    (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    ((if t < c then a t else b (t-c))-soften L c δ a b t)^2 ≤
      if t ∈ Ico c (c+⌊δ*L⌋₊) then 4 else 0 := by
  have hl : 0 < L := by omega
  have hr : 0 ≤ ramp L c δ t := le_min zero_le_one (by positivity)
  have hu : ramp L c δ t ≤ 1 := min_le_left _ _
  by_cases h : t < c
  · have he : ramp L c δ t = 0 := by simp [ramp,Nat.sub_eq_zero_of_le h]
    simp [soften,he,h,mem_Ico,not_le.mpr h]
  rw [if_neg h]
  split
  · have hh : |soften L c δ a b t| ≤ 1 := by
      unfold soften
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg hr]
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr hu) (ha t),mul_le_of_le_one_right hr (hb (t-c))]
    have h' := (abs_sub _ _).trans (add_le_add (hb (t-c)) hh)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h' 2).trans_eq (by norm_num)
  · rename_i hn
    have ht' : ⌊δ*L⌋₊ < t+1-c := by rw [mem_Ico] at hn; omega
    have he : ramp L c δ t = 1 := min_eq_left ((one_le_div (by positivity)).mpr
      ((Nat.lt_floor_add_one _).le.trans (by exact_mod_cast ht')))
    simp [soften,he]

theorem soft_mean (he : 0 < ε) (c : ℕ) (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1)
    (hg : ∀ t < L, g t = if t < c then a t else b (t-c)) :
    (∑ i : Fin L, (g i.val - soften L c (cutWidth ε) a b i.val)^2)/(L:ℝ) ≤ (ε/2)^2 := by
  by_cases hl : L = 0
  · simp [hl,sq_nonneg]
  have hd : 0 < cutWidth ε := by unfold cutWidth; positivity
  apply (div_le_iff₀ (by positivity)).mpr
  rw [Fin.sum_univ_eq_sum_range (fun t => (g t - soften L c (cutWidth ε) a b t)^2) L]
  let I := Ico c (c+⌊cutWidth ε*L⌋₊)
  apply le_trans (b := ∑ t ∈ range L, if t ∈ I then (4:ℝ) else 0)
  · apply sum_le_sum
    intro t ht
    rw [hg t (mem_range.mp ht)]
    exact soft_error hd c t (mem_range.mp ht) ha hb
  rw [← sum_filter]
  apply le_trans (b := ∑ _ ∈ I, (4:ℝ))
  · apply sum_le_sum_of_subset_of_nonneg (fun t ht => (mem_filter.mp ht).2)
    intros; norm_num
  unfold I
  rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]
  have h := Nat.floor_le (show 0 ≤ cutWidth ε*L by positivity)
  unfold cutWidth at *
  linarith

end
end Liouville.Interval
