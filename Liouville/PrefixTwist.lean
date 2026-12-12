import Liouville.PrefixCriterion
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

theorem twist_norm (n : ℕ) (v : ℝ) : ‖twist n v‖ = 1 := by
  rw [twist,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im]
  simp

theorem twist_step (v : ℝ) (hn : 0 < N) :
    ‖twist (N+1) v - twist N v‖ * (N:ℝ) ≤ 2*|v| := by
  let t := Real.log (↑(N+1:ℕ):ℝ) - Real.log N
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hp (by simp))
  have hb : t*(N:ℝ) ≤ 1 := by
    unfold t
    rw [Nat.cast_succ]
    linarith [Mertens.log_ratio hp (show 0 < (N:ℝ)+1 by positivity)]
  let z := Complex.I * (v:ℂ) * t
  have he : twist (N+1) v - twist N v = (Complex.exp z - 1) * twist N v := by
    rw [sub_mul,one_mul,twist,twist,← Complex.exp_add]
    unfold z t
    rw [Complex.ofReal_sub]
    ring_nf
  have hz : ‖z‖ = |v| * t := by
    simp [z,abs_of_nonneg ht]
  have hh : ‖Complex.exp z - 1‖ ≤ 2*‖z‖ := by
    rcases le_total ‖z‖ 1 with h|h
    · exact Complex.norm_exp_sub_one_le h
    have hu : ‖Complex.exp z‖ = 1 := by simp [z,Complex.norm_exp]
    linarith [norm_sub_le (Complex.exp z) (1:ℂ),norm_one (α:=ℂ)]
  rw [he,norm_mul,twist_norm,mul_one]
  rw [hz] at hh
  linarith only [mul_le_mul_of_nonneg_right hh hp.le,
    mul_le_mul_of_nonneg_left hb (abs_nonneg v)]

def partialSum (g : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Ioc 0 N, g n

theorem partial_step (g : ℕ → ℂ) (v : ℝ) (N : ℕ) :
    partialSum (fun n => twist n v * g n) N - twist N v * partialSum g N =
    ∑ n ∈ Ioc 0 (N-1), (twist n v - twist (n+1) v) * partialSum g n := by
  induction N with
  | zero => simp [partialSum]
  | succ n ih =>
    cases n with
    | zero => simp [partialSum]
    | succ n =>
      rw [Nat.succ_sub_one,sum_Ioc_succ_top (Nat.zero_le n)]
      simp only [Nat.succ_sub_one] at ih
      rw [← ih]
      unfold partialSum
      rw [sum_Ioc_succ_top (Nat.zero_le (n+1)),sum_Ioc_succ_top (Nat.zero_le (n+1))]
      ring
end
end Liouville.Prefix
