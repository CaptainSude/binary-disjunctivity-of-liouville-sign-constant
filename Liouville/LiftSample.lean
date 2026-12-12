import Liouville.Subgrid
import Liouville.HilbertCut
namespace Liouville.Subgrid
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- A finite sample of tile restrictions. M is stored as m+1.
The two sets of weights need only have mass at most one. -/
structure LiftSample (b ε C τ B : ℝ) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  p : I → ℕ
  w : I → ℝ
  μ : J → ℝ
  hw : ∀ i, 0 ≤ w i
  hμ : ∀ j, 0 ≤ μ j
  wp : ∑ i, w i ≤ 1
  wt : ∑ j, μ j ≤ 1
  m : ℕ
  base : J → ℝ
  base_pos : ∀ j, 0 ≤ base j
  restricted : J → I → ℝ
  pos : ∀ j i, 0 ≤ restricted j i
  small : ∑ j, μ j * base j ^ (m+1) ≤ τ ^ (m+1)
  compare : ∀ j, Comparison p w
    (fun i => |restricted j i ^ (m+1) - base j ^ (m+1)|) (τ ^ (m+1))
  energy : J → I → ℝ
  bound : ∑ j, μ j * ∑ i, w i * energy j i ≤ B
  response : J → I → ℝ
  direct : ∀ j i, |response j i| ≤ ε * (1 + energy j i) + C * restricted j i
  link : |b| ≤ τ + ∑ j, μ j * ∑ i, w i * |response j i|

namespace LiftSample
attribute [local instance] fi fj
variable {b ε C τ B : ℝ} (S : LiftSample b ε C τ B)

theorem tile (ht : 0 < τ) (j : S.J) :
    (∑ i, S.w i * S.restricted j i) * τ ^ S.m ≤
      2 * τ ^ (S.m+1) + S.base j ^ (S.m+1) := by
  have h (i : S.I) : S.restricted j i * τ ^ S.m ≤
      τ ^ (S.m+1) + |S.restricted j i ^ (S.m+1) - S.base j ^ (S.m+1)| +
        S.base j ^ (S.m+1) := by
    have hu := root_error (S.pos j i) (le_refl (0:ℝ)) ht S.m
    simp only [sub_zero,zero_pow (Nat.succ_ne_zero _),abs_of_nonneg (S.pos j i),
      abs_of_nonneg (pow_nonneg (S.pos j i) _)] at hu
    linarith [le_abs_self (S.restricted j i ^ (S.m+1) - S.base j ^ (S.m+1))]
  have he := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (S.hw i)
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul] at he
  have hbase : 0 ≤ S.base j ^ (S.m+1) := by
    exact pow_nonneg (S.base_pos j) _
  linarith [(S.compare j).estimate S.hw,
    mul_le_of_le_one_left (pow_nonneg ht.le (S.m+1)) S.wp,mul_le_of_le_one_left hbase S.wp]

theorem average (ht : 0 < τ) :
    ∑ j, S.μ j * ∑ i, S.w i * S.restricted j i ≤ 3*τ := by
  have h := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (S.tile ht j) (S.hμ j)
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul] at h
  apply le_of_mul_le_mul_right _ (pow_pos ht S.m)
  have hw := mul_le_of_le_one_left (pow_nonneg ht.le (S.m+1)) S.wt
  have hs := S.small
  rw [pow_succ] at hw hs h
  linarith

include S in
theorem estimate (ht : 0 < τ) (he : 0 < ε) (hc : 0 ≤ C) :
    |b| ≤ τ + (ε*(1+B) + C*(3*τ)) := by
  apply S.link.trans
  apply add_le_add le_rfl
  have h (j : S.J) : ∑ i, S.w i * |S.response j i| ≤
      ε*(1+∑ i, S.w i * S.energy j i) + C*(∑ i, S.w i * S.restricted j i) := by
    apply (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (S.direct j i) (S.hw i)).trans
    simp only [mul_left_comm (S.w _) ε,mul_left_comm (S.w _) C,mul_add,mul_one,
      sum_add_distrib,← mul_sum,← sum_mul]
    linarith [mul_le_mul_of_nonneg_left S.wp he.le]
  apply (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (S.hμ j)).trans
  simp only [mul_left_comm (S.μ _) ε,mul_left_comm (S.μ _) C,mul_add,mul_one,
    sum_add_distrib,← mul_sum,← sum_mul]
  linarith [mul_le_mul_of_nonneg_left S.wt he.le,mul_le_mul_of_nonneg_left S.bound he.le,
    mul_le_mul_of_nonneg_left (S.average ht) hc]

end LiftSample
end
end Liouville.Subgrid
