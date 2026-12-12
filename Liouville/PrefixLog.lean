import Liouville.PrefixConvolution
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

theorem log_total (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n = Real.log (N.factorial:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),ih,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),add_comm]

theorem log_error (χ : DirichletCharacter ℂ q) (v : ℝ) (hn : 1 ≤ N) :
    Real.log N * ‖poly χ (Ioc 0 N) v‖ ≤ ‖logSum χ v N‖ + N := by
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn)
  rw [← abs_of_nonneg hl,← Real.norm_eq_abs,← norm_smul]
  apply (norm_le_norm_sub_add _ (logSum χ v N)).trans
  rw [add_comm (‖logSum χ v N‖)]
  apply add_le_add_right
  rw [poly,logSum,smul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  trans ∑ n ∈ Ioc 0 N, (Real.log N - Real.log n)
  · apply sum_le_sum
    intro n h
    obtain ⟨ha,hb⟩ := mem_Ioc.mp h
    have he := Real.log_le_log (by positivity : 0 < (n:ℝ)) (Nat.cast_le.mpr hb)
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr he)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr he) (mode_norm χ v n)
  rw [sum_sub_distrib,log_total,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  have ht := Mertens.log_lo hn
  unfold Mertens.L at ht
  linarith

theorem harmonic (hn : 1 ≤ N) : ∑ d ∈ Ioc 0 N, 1/(d:ℝ) ≤ 1+Real.log N := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),Nat.cast_succ]
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have he := Mertens.log_ratio (by positivity : 0 < (n:ℝ)+1) hp
    have ht : 1/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1)-Real.log n := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

theorem count (hn : 1 ≤ N) :
    ∑ m ∈ Ioc 0 N, (↑(N/m):ℝ) ≤ N*(1+Real.log N) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic hn) (Nat.cast_nonneg N))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have hp := (mem_Ioc.mp hm).1
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self N m
end
end Liouville.Prefix
