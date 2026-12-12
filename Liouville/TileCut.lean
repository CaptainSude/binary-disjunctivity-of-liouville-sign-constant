import Liouville.Trim
namespace Liouville.Subgrid
open Finset
noncomputable section

def ramp (b w t : ℕ) : ℝ := min 1 (((t-b:ℕ):ℝ)/w)
def sharp (b : ℕ) (u v : ℕ → ℝ) (t : ℕ) := if t < b then u t else v t
def blend (b w : ℕ) (u v : ℕ → ℝ) (t : ℕ) :=
  (1-ramp b w t)*u t + ramp b w t * v t

theorem ramp_range (b w t : ℕ) : ramp b w t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

theorem ramp_slope (b w t : ℕ) : |ramp b w (t+1) - ramp b w t| ≤ 1/(w:ℝ) := by
  have h₀ : (↑(t-b):ℝ)/w ≤ (↑(t+1-b):ℝ)/w :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : t-b ≤ t+1-b)) (by positivity)
  have h₁ : (↑(t+1-b):ℝ)/w ≤ (↑(t-b):ℝ)/w + 1/(w:ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : t+1-b ≤ t-b+1)) (by positivity)
  unfold ramp
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min le_rfl h₀))]
  rcases le_total 1 ((↑(t-b):ℝ)/w) with h|h
  · rw [min_eq_left h,min_eq_left (h.trans h₀),sub_self]
    positivity
  rw [min_eq_right h]
  linarith [min_le_right (1:ℝ) ((↑(t+1-b):ℝ)/w)]

variable {u v : ℕ → ℝ}

theorem blend_small (hu : ∀ t, |u t| ≤ 1) (hv : ∀ t, |v t| ≤ 1) (b w t : ℕ) :
    |blend b w u v t| ≤ 1 := by
  obtain ⟨hl,hh⟩ := ramp_range b w t
  unfold blend
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr hh)]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hh) (hu t),mul_le_of_le_one_right hl (hv t)]

theorem cut_square (hu : ∀ t, |u t| ≤ 1) (hv : ∀ t, |v t| ≤ 1)
    (N b : ℕ) {w : ℕ} (hw : 0 < w) :
    (∑ t ∈ range N, (sharp b u v t - blend b w u v t)^2) ≤ 4*(w:ℝ) := by
  let d := fun t => (sharp b u v t - blend b w u v t)^2
  have h (t : ℕ) : d t ≤ if t ∈ Ico b (b+w) then 4 else 0 := by
    unfold d
    split
    · have hs : |sharp b u v t| ≤ 1 := by unfold sharp; split; exact hu t; exact hv t
      have hd := (abs_sub _ _).trans (add_le_add hs (blend_small hu hv b w t))
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans (by norm_num)
    · rename_i ht
      rw [mem_Ico] at ht
      by_cases h₀ : t < b
      · simp [sharp,blend,h₀,ramp,Nat.sub_eq_zero_of_le h₀.le]
      have h₁ : 1 ≤ ((t-b:ℕ):ℝ)/w := by
        rw [le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast (by omega : w ≤ t-b)
      simp [sharp,blend,h₀,ramp,min_eq_left h₁]
  apply (sum_le_sum (s := range N) (fun t _ => h t)).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : (range N).filter (fun t => t ∈ Ico b (b+w)) ⊆ Ico b (b+w) :=
    fun _ ht => (mem_filter.mp ht).2
  exact_mod_cast (by simpa using card_le_card hs)

end
end Liouville.Subgrid
