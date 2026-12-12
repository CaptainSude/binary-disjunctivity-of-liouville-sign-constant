import Liouville.RangeBridge
namespace Liouville.LocalSieve
open Finset
noncomputable section
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem aligned (s : Finset ι) (f : E) (g : ι → E) :
    (∑ i ∈ s, ‖inner ℂ f (g i)‖)^2 ≤
      ‖f‖^2 * ∑ i ∈ s, ∑ j ∈ s, ‖inner ℂ (g i) (g j)‖ := by
  choose c hc he using fun i => Complex.exists_norm_eq_mul_self (inner ℂ f (g i))
  let u := fun i => c i • g i
  have ht : inner ℂ f (∑ i ∈ s, u i) = ((∑ i ∈ s, ‖inner ℂ f (g i)‖ : ℝ) : ℂ) := by
    rw [inner_sum,Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => (inner_smul_right _ _ _).trans (he i).symm
  have hh := norm_inner_le_norm (𝕜 := ℂ) f (∑ i ∈ s, u i)
  rw [ht,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hh
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hz : ‖inner ℂ (∑ i ∈ s, u i) (∑ i ∈ s, u i)‖ = ‖∑ i ∈ s, u i‖^2 := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    simp
  rw [← hz,sum_inner]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [inner_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  simp [u,inner_smul_left,inner_smul_right,hc]

theorem pair {s : Finset ι} {f : E} {g : ι → E} {r b a e : ℝ}
    (hr : 0 ≤ r) (he : 0 ≤ e) (hf : ‖f‖^2 ≤ a)
    (hc : ∀ i ∈ s, r ≤ ‖inner ℂ f (g i)‖) (hn : ∀ i ∈ s, ‖g i‖^2 ≤ b)
    (hk : a*(s.card*(b+s.card*e)) < ((s.card:ℝ)*r)^2) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ e < ‖inner ℂ (g i) (g j)‖ := by
  classical
  by_contra! h
  have hl : (s.card:ℝ)*r ≤ ∑ i ∈ s, ‖inner ℂ f (g i)‖ := by
    simpa using sum_le_sum hc
  apply hk.not_ge
  apply (pow_le_pow_left₀ (by positivity) hl 2).trans
  apply (aligned s f g).trans
  refine mul_le_mul hf ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) ((sq_nonneg _).trans hf)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have hh (j) (hj : j ∈ s) : ‖inner ℂ (g i) (g j)‖ ≤ (if i = j then b else 0)+e := by
    split
    · next eq =>
        subst j
        exact (norm_inner_le_norm _ _).trans (by rw [← sq]; exact (hn i hi).trans (le_add_of_nonneg_right he))
    · next ne => simpa using h i hi j hj ne
  apply (sum_le_sum hh).trans
  simp [sum_add_distrib,hi]
end
end Liouville.LocalSieve
