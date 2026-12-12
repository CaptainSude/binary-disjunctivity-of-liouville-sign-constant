import Liouville.TowerParameters
namespace Liouville.Tower
open Schedule
noncomputable section
variable {K τ : ℝ} {d k T c a D A : ℕ}

private theorem dominate {s t : ℝ} (S R : ℝ) (hS : 0 < S) (hs : 0 < s) (ht : 0 < t) :
    ∃ n : ℕ, 0 < n ∧ S ≤ n*s ∧ R ≤ n*t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (S/s) (R/t))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have hp := (div_pos hS hs).trans h₁
  exact ⟨n,by exact_mod_cast hp, (div_lt_iff₀ hs).mp h₁ |>.le,
    (div_lt_iff₀ ht).mp h₂ |>.le⟩

theorem choose_frontier (hk : 0 < K) (ht : 0 < τ) :
    ∃ J d : ℕ, 0 < J ∧ 0 < d ∧ 16*K ≤ J*τ ∧ 2*K ≤ d*τ^2 := by
  obtain ⟨N,hp,h₁,h₂⟩ := dominate (16*K) (2*K) (by positivity) ht (pow_pos ht 2)
  exact ⟨N,N,hp,hp,h₁,h₂⟩

/-- The same constant c controls the inverse starting density, the
deletion allowance and the residual error at every iteration count T. -/
structure Rates (K τ : ℝ) (d k T c a : ℕ) (ξ β : ℝ) : Prop where
  xp : 0 < ξ
  bp : 0 < β
  ap : 0 < a
  loss : 4*(T:ℝ)*ξ ≤ 1
  thin : 4*K*β ≤ ξ*τ
  frequent : β*(6*(vertexCost d k:ℝ)) ≤ 1
  allowance : 16 ≤ a*τ*β
  ale : a ≤ c*T
  ble : 1/((c:ℝ)*T) ≤ β
  remainder : ∀ {ρ Y W : ℝ}, 0 ≤ Y → 0 ≤ W → ρ ≤ Y*W/((c:ℝ)*T) → ρ ≤ τ^2/(32*K)*β*Y*W

theorem choose_coefficients (hk : 0 < K) (ht : 0 < τ) (d k : ℕ) :
    ∃ D c : ℕ, 0 < D ∧ D ≤ c ∧ 16*K ≤ D*τ ∧ 6*(vertexCost d k:ℝ) ≤ D ∧
      16*(D:ℝ) ≤ c*τ ∧ 32*K*D ≤ c*τ^2 := by
  obtain ⟨D,hD,h₁,h₂⟩ := dominate (16*K) (6*(vertexCost d k:ℝ)) (by positivity) ht zero_lt_one
  obtain ⟨A,hA,h₃,h₄⟩ := dominate (16*(D:ℝ)) (32*K*D) (by positivity) ht (pow_pos ht 2)
  have hh : (A:ℝ) ≤ (D+A:ℕ) := by exact_mod_cast Nat.le_add_left A D
  exact ⟨D,D+A,hD,Nat.le_add_right _ _,h₁,by simpa using h₂,
    h₃.trans (mul_le_mul_of_nonneg_right hh ht.le),
    h₄.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))⟩
end
end Liouville.Tower
