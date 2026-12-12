import Liouville.Exceptions

namespace Liouville.Subgrid
open Finset
noncomputable section
variable {I : Type} [Fintype I] {p : I → ℕ} {w : I → ℝ}

/-- The exceptional primes can depend on the piece. No union bound over
the number of pieces occurs in the final weighted estimate. -/
structure Comparison (p : I → ℕ) (w : I → ℝ) (error : I → ℝ) (target : ℝ) where
  pieces : ℕ
  weight : Fin pieces → ℝ
  pos : ∀ j, 0 ≤ weight j
  bad : Fin pieces → Finset ℕ
  B : ℕ
  dimension : ℕ
  reduce : ∀ j, Reduction B dimension (bad j)
  injective : Function.Injective p
  peak : ℝ
  nonneg : 0 ≤ peak
  small : ∀ i, w i ≤ peak
  base : ℝ
  majorize : ∀ i, error i ≤ base +
    ∑ j, weight j * (if p i ∈ bad j then 1 else 0)
  budget : (∑ i, w i)*base + (∑ j, weight j) * (cap B dimension * peak) ≤ target

namespace Comparison
variable {e : I → ℝ} {t : ℝ} (A : Comparison p w e t)

theorem exceptional (j : Fin A.pieces) :
    ∑ i, w i * (if p i ∈ A.bad j then (1:ℝ) else 0) ≤
      cap A.B A.dimension * A.peak := by
  let s := univ.filter fun i => p i ∈ A.bad j
  have hs : s.card ≤ (A.bad j).card :=
    card_le_card_of_injOn p (fun i hi => (mem_filter.mp hi).2) A.injective.injOn
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  have hh := sum_le_card_nsmul s w A.peak (fun i _ => A.small i)
  rw [nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hs.trans (A.reduce j).card)) A.nonneg)

include A in
theorem estimate (hw : ∀ i, 0 ≤ w i) : ∑ i, w i * e i ≤ t := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (A.majorize i) (hw i))).trans ?_
  simp only [mul_add,mul_sum,sum_add_distrib]
  rw [← sum_mul,sum_comm]
  refine le_trans ?_ A.budget
  apply add_le_add le_rfl
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  have he := A.exceptional j
  simp_rw [mul_left_comm (w _) (A.weight j),← mul_sum]
  exact mul_le_mul_of_nonneg_left he (A.pos j)
end Comparison
end
end Liouville.Subgrid

namespace Liouville.Subgrid
open Finset
noncomputable section

theorem power_diff {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (n : ℕ) :
    (x-y)^(n+1) ≤ x^(n+1) - y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := hy.trans h
    have he := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h)
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h (n+1)) hy
    have ht := mul_le_mul_of_nonneg_left h (pow_nonneg hy (n+1))
    rw [pow_succ _ (n+1),pow_succ x (n+1),pow_succ y (n+1)]
    linarith

theorem root_error {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (n : ℕ) :
    |x-y| * t^n ≤ t^(n+1) + |x^(n+1)-y^(n+1)| := by
  by_cases h : |x-y| ≤ t
  · rw [pow_succ']
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg ht.le _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (le_of_not_ge h) n)
    (abs_nonneg (x-y))
  rw [← pow_succ'] at hu
  refine hu.trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rcases le_total y x with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (power_diff hy he n).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_sub_comm (x^(n+1)),abs_of_nonneg (sub_nonneg.mpr he)]
    exact (power_diff hx he n).trans (le_abs_self _)

theorem mean_root {I : Type} [Fintype I] {w x y : I → ℝ} {t : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ht : 0 < t) (n : ℕ)
    (h : ∑ i, w i * |x i^(n+1)-y i^(n+1)| ≤ (∑ i, w i)*t^(n+1)) :
    ∑ i, w i * |x i-y i| ≤ (∑ i, w i)*(2*t) := by
  apply le_of_mul_le_mul_right _ (pow_pos ht n)
  have he := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (root_error (hx i) (hy i) ht n) (hw i))
  simp only [mul_add,sum_add_distrib,← sum_mul,← mul_assoc] at he
  rw [pow_succ t n] at h he
  linarith
end
end Liouville.Subgrid
