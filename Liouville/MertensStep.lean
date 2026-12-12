import Liouville.MertensLower
namespace Liouville.Mertens
open Finset Residues Filter Topology
noncomputable section

def B (n : ℕ) := R n - Real.log (L n) - (W n - L n + 4)/L n

theorem log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < L n :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

theorem log_step {n : ℕ} (hn : 2 ≤ n) : L n ≤ L (n+1) ∧ L (n+1) ≤ L n + 1 := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  unfold L
  rw [Nat.cast_succ]
  refine ⟨Real.log_le_log hp (by linarith),?_⟩
  apply le_of_mul_le_mul_right _ hp
  linarith [log_ratio hp (show 0 < (n:ℝ)+1 by positivity)]

theorem step_weights (n : ℕ) :
    W (n+1)-W n = (R (n+1)-R n)*L (n+1) := by
  simp only [W,R,L,primes,sum_filter,sum_range_succ,add_sub_cancel_left]
  split <;> ring

theorem log_change {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a*(1/a-1/b) ≤ Real.log b - Real.log a ∧
    Real.log b - Real.log a ≤ b*(1/a-1/b) := by
  have hb := ha.trans_le hab
  constructor
  · rw [show a*(1/a-1/b) = (b-a)/b by field_simp,div_le_iff₀ hb]
    linarith [log_ratio hb ha]
  rw [show b*(1/a-1/b) = (b-a)/a by field_simp,le_div_iff₀ ha]
  exact log_ratio ha hb

theorem step_eq {n : ℕ} (hn : 2 ≤ n) : B (n+1)-B n =
    (W n+4)*(1/L n - 1/L (n+1)) - (Real.log (L (n+1))-Real.log (L n)) := by
  have hp := log_pos hn
  have hq := log_pos (show 2 ≤ n+1 by omega)
  unfold B
  rw [show W (n+1) = (R (n+1)-R n)*L (n+1)+W n from sub_eq_iff_eq_add.mp (step_weights n)]
  field_simp
  ring

theorem step {n : ℕ} (hn : 2 ≤ n) :
    B n ≤ B (n+1) ∧ B (n+1)-B n ≤ 7*(1/L n - 1/L (n+1)) := by
  have hp := log_pos hn
  obtain ⟨hl,hu⟩ := log_step hn
  have hh := log_change hp hl
  have hd := sub_nonneg.mpr (one_div_le_one_div_of_le hp hl)
  have h₁ : L (n+1) ≤ W n+4 := by linarith [lower (show 1 ≤ n by omega)]
  have h₂ : W n+4 ≤ L n+7 := by
    linarith [upper (show 1 ≤ n by omega), Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  rw [← sub_nonneg,step_eq hn]
  constructor <;> linarith only [hh.1,hh.2,mul_le_mul_of_nonneg_right h₁ hd,
    mul_le_mul_of_nonneg_right h₂ hd]

end
end Liouville.Mertens
