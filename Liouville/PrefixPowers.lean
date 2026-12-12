import Liouville.PrefixFormula
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

open Explicit DirichletBounds
variable (χ : DirichletCharacter ℂ q) (v : ℝ)

theorem signed_prime {p : ℕ} (hp : p.Prime) :
    signed χ v p + vonMangoldt p • plain χ v p = 0 := by
  rw [signed,mode_plain]
  simp [sign,Liouville.omega,Nat.primeFactorsList_prime hp]

theorem signed_error (N : ℕ) :
    ‖partialSum (signed χ v) N + psiSum χ (N+1) v‖ ≤
      2*(Real.sqrt (N+1)*Real.log (N+1)) := by
  let x : ℝ := N+1
  have ha : partialSum (signed χ v) N = ∑ n ∈ integers x, signed χ v n := by
    rw [show integers x = _ from integers_eq N,sum_insert (by simp)]
    simp [signed,partialSum]
  rw [ha,psiSum,← sum_add_distrib]
  have he : ∑ n ∈ integers x, (signed χ v n + vonMangoldt n • plain χ v n) =
      ∑ n ∈ higher x, (signed χ v n + vonMangoldt n • plain χ v n) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hh
    by_cases hp : n.Prime
    · exact signed_prime χ v hp
    have hu : ¬ IsPrimePow n := fun h => hh (mem_filter.mpr ⟨hn,h,hp⟩)
    simp [signed,vonMangoldt_eq_zero_iff.mpr hu]
  change ‖∑ n ∈ integers x, (signed χ v n + vonMangoldt n • plain χ v n)‖ ≤ _
  rw [he]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (higher_bound (by unfold x; simp : 1 ≤ x))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  apply (norm_add_le _ _).trans
  rw [signed,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,two_mul]
  exact add_le_add (mul_le_of_le_one_right vonMangoldt_nonneg (mode_norm χ v n))
    (mul_le_of_le_one_right vonMangoldt_nonneg (plain_norm χ v n))
end
end Liouville.Prefix
