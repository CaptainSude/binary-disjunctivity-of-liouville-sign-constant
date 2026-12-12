import Liouville.TowerPotential
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {T i : ℕ} {δ δ' c w w' : ℝ}

theorem potential.restrict (hp : potential T i c w δ)
    (hc : 0 < c) (hd : 0 < δ) (hs : w' ≤ w)
    (hu : δ ≤ δ' ∨ (2*w' ≤ w ∧ 3*δ/4 ≤ δ')) :
    potential T i c w' δ' := by
  unfold potential at *
  have h : 0 ≤ ((T:ℝ)+i)*c := by positivity
  rcases hu with h₁|⟨h₁,h₂⟩
  · exact (mul_le_mul_of_nonneg_left hs h).trans
      (hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h₁ 2) (Nat.cast_nonneg _)))
  have hh : δ^2 ≤ 2*δ'^2 := by nlinarith [pow_le_pow_left₀ (by positivity) h₂ 2]
  linarith only [hp,mul_le_mul_of_nonneg_left h₁ h,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) T)]

structure Iteration (S : Type*) (T P : ℕ) (c K τ ξ : ℝ) where
  rank : S → ℕ
  mass : S → ℝ
  density : S → ℝ
  modulus : S → ℕ
  weight : ∀ x, 0 ≤ mass x
  expansion : ∀ x, density x ≤ K*mass x + τ/4
  step : ∀ x, τ ≤ density x → ∃ y, mass y ≤ mass x ∧
    ((P * modulus x ≤ modulus y ∧ (1-ξ)*density x ≤ density y) ∨
      (rank y < rank x ∧ modulus x ≤ modulus y ∧
        (density x ≤ density y ∨ (2*mass y ≤ mass x ∧ 3*density x/4 ≤ density y))))
  cost : 4*(T:ℝ)*ξ ≤ 1
  margin : 2*K*τ ≤ c
  length : 0 < T
  capital : 0 < c
  constant_pos : 0 < K
  loss : 0 ≤ ξ
  floor_pos : 0 < τ
end
end Liouville.Tower
