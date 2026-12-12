import Liouville.PrefixSmall
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

variable (χ : DirichletCharacter ℂ q) (v : ℝ) {b : ℂ}

theorem conv_error (hb : ‖b‖ ≤ 1+Real.log M) (hn : 1 ≤ N) (ht : 1 ≤ M) (he : 0 < ε)
    (h : ∀ y : ℕ, M ≤ y → ‖∑ n ∈ Ioc 0 y, errorTerm χ v b n‖ ≤ ε*y) :
    ‖conv χ v (errorTerm χ v b) N‖ ≤
      ε*(N*(1+Real.log N)) + N*(1+Real.log M)^2*2 := by
  have hl := Real.log_nonneg (by exact_mod_cast ht : 1 ≤ (M:ℝ))
  have hp : 0 ≤ 1+Real.log M := by positivity
  apply (norm_sum_le _ _).trans
  trans ∑ m ∈ Ioc 0 N, (ε*(↑(N/m):ℝ)+(↑(min M (N/m)):ℝ)*((1+Real.log M)*2))
  · apply sum_le_sum
    intro m _
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (mode_norm χ v m)).trans
    rcases le_total M (N/m) with ha|ha
    · exact (h _ ha).trans (le_add_of_nonneg_right (by positivity))
    rw [min_eq_right ha]
    exact (crude χ v hb ha).trans (le_add_of_nonneg_left (by positivity))
  rw [sum_add_distrib,← mul_sum,← sum_mul,sq,← mul_assoc (N:ℝ) (1+Real.log M),mul_assoc ((N:ℝ)*(1+Real.log M))]
  exact add_le_add (mul_le_mul_of_nonneg_left (count hn) he.le)
    (mul_le_mul_of_nonneg_right (small_count N ht) (by positivity))

theorem reduction (hb : ‖b‖ ≤ 1+Real.log M) (hn : 1 ≤ N) (ht : 1 ≤ M) (he : 0 < ε)
    (h : ∀ y : ℕ, M ≤ y → ‖∑ n ∈ Ioc 0 y, errorTerm χ v b n‖ ≤ ε*y) :
    Real.log N * ‖poly χ (Ioc 0 N) v‖ ≤
      N*(2 + ε*(1+Real.log N) + (1+Real.log M)^2*3) := by
  have ha : conv χ v (errorTerm χ v b) N = logSum χ v N + b * conv χ v (plain χ v) N := by
    rw [← signed_conv]
    simp only [conv,errorTerm,sum_add_distrib,← mul_sum _ _ b,mul_add]
    rw [mul_sum]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro m _
    rw [mul_left_comm]
  have hh := conv_error χ v hb hn ht he h
  rw [ha] at hh
  have hu := norm_sub_le (logSum χ v N + b * conv χ v (plain χ v) N) (b * conv χ v (plain χ v) N)
  rw [add_sub_cancel_right] at hu
  have hw : ‖b * conv χ v (plain χ v) N‖ ≤ (1+Real.log M)*N := by
    rw [norm_mul]
    exact mul_le_mul hb (plain_conv χ v N) (norm_nonneg _) ((norm_nonneg _).trans hb)
  have hl := Real.log_nonneg (by exact_mod_cast ht : 1 ≤ (M:ℝ))
  linarith only [log_error χ v hn,hh,hu,hw,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (show 0 ≤ Real.log M + (Real.log M)^2 by positivity)]
end
end Liouville.Prefix
