import Liouville.TwistPowers
namespace Liouville.Explicit
open Finset Filter Topology Spectrum
noncomputable section
open ArithmeticFunction

def psi (x v : ℝ) := ∑ n ∈ integers x, vonMangoldt n • twist n v

theorem remove_powers {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    ‖psi x v - theta x v‖ ≤ Real.sqrt x * Real.log x := by
  have hs : (integers x).filter Nat.Prime = below x := by
    ext n
    simp only [integers,below,Residues.primesTo,mem_filter]
    tauto
  have he : psi x v - theta x v = ∑ n ∈ higher x, vonMangoldt n • twist n v := by
    rw [psi,← sum_filter_add_sum_filter_not _ Nat.Prime,sub_eq_iff_eq_add,add_comm]
    congr 1
    · symm
      apply sum_subset
      · intro n hn
        exact mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.2⟩
      intro n hn h
      have hu : ¬ IsPrimePow n := fun hq => h (mem_filter.mpr
        ⟨(mem_filter.mp hn).1,hq,(mem_filter.mp hn).2⟩)
      rw [vonMangoldt_eq_zero_iff.mpr hu,zero_smul]
    rw [theta,← hs]
    exact sum_congr rfl fun n hn => by rw [term,vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [he]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (higher_bound hx)
  apply sum_le_sum
  intro n _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,twist,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im]
  simp

def PsiEstimate := ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ v : ℝ,
  ‖psi x v - main x v‖ ≤ C*x^((3:ℝ)/4)*(Real.log (x*(2+|v|)))^3

end
end Liouville.Explicit
