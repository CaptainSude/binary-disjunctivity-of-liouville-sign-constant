import Liouville.MellinBridge
namespace Liouville.DirichletBounds
open Finset Filter Topology Spectrum Characters ArithmeticFunction Explicit
noncomputable section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def psiSum (x v : ℝ) := ∑ n ∈ integers x, vonMangoldt n • (χ n * twist n v)
def logTerm (v : ℝ) (p : ℕ) := Real.log p • (χ p * twist p v)
def thetaSum (x v : ℝ) := ∑ p ∈ below x, logTerm χ v p

theorem remove_powers {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    ‖psiSum χ x v - thetaSum χ x v‖ ≤ Real.sqrt x * Real.log x := by
  have hs : (integers x).filter Nat.Prime = below x := by
    ext n
    simp only [integers,below,Residues.primesTo,mem_filter]
    tauto
  have he : psiSum χ x v - thetaSum χ x v = ∑ n ∈ higher x, vonMangoldt n • (χ n * twist n v) := by
    rw [psiSum,← sum_filter_add_sum_filter_not _ Nat.Prime,sub_eq_iff_eq_add,add_comm]
    congr 1
    · symm
      apply sum_subset
      · intro n hn
        exact mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.2⟩
      intro n hn h
      have hu : ¬ IsPrimePow n := fun hq => h (mem_filter.mpr
        ⟨(mem_filter.mp hn).1,hq,(mem_filter.mp hn).2⟩)
      rw [vonMangoldt_eq_zero_iff.mpr hu,zero_smul]
    rw [thetaSum,← hs]
    exact sum_congr rfl fun n hn => by rw [logTerm,vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [he]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (higher_bound hx)
  apply sum_le_sum
  intro n _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,norm_mul,show ‖twist n v‖ = 1 by rw [twist,Complex.norm_exp]; simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im]; simp,mul_one]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)

def PsiBound := ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ v : ℝ,
  ‖psiSum χ x v‖ ≤ 2*x*Mellin.weight v + C*x^((3:ℝ)/4)*(Real.log (x*(2+|v|)))^3

end
end Liouville.DirichletBounds
