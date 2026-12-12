import Liouville.MertensBands
namespace Liouville.Mertens
open Finset Residues Filter Topology
noncomputable section
open ArithmeticFunction Residues.Cyclic

theorem power_limit :
    Tendsto (fun n : ℕ => (∑ p ∈ extra n, vonMangoldt p) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.const_div_atTop (2*Real.log 4))
  · exact Eventually.of_forall fun n => div_nonneg
      (sum_nonneg fun _ _ => vonMangoldt_nonneg) (Nat.cast_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := by positivity
  have hu : ((2*n).sqrt:ℝ) ≤ 2*Real.sqrt n := by
    have he : ((2*n).sqrt:ℝ)^2 ≤ 2*n := by exact_mod_cast (show (2*n).sqrt^2 ≤ 2*n by
      rw [sq]; exact Nat.sqrt_le _)
    nlinarith [Real.sq_sqrt hp.le]
  apply (div_le_div_of_nonneg_right ((power_bound n).trans
    (mul_le_mul_of_nonneg_right hu (Real.log_nonneg (by norm_num)))) hp.le).trans
  rw [div_le_div_iff₀ hp hs]
  exact le_of_eq (by linear_combination 2*Real.log 4 * Real.sq_sqrt hp.le)

theorem count_bounds {n : ℕ} (hn : 2 ≤ n) :
    weight n / (1+Real.log 2/L n) ≤ Real.log n * (intervalPrimes n).card ∧
    Real.log n * (intervalPrimes n).card ≤ weight n := by
  have hp := log_pos hn
  have hq : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log 2 := by positivity
  have ha : weight n ≤ ∑ _p ∈ intervalPrimes n, (L n + Real.log 2) := by
    apply sum_le_sum
    intro p h
    obtain ⟨⟨_,hu⟩,hpr⟩ := in_interval.mp h
    rw [L,add_comm,← Real.log_mul (by norm_num) hq.ne']
    exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hu)
  have hb : ∑ _p ∈ intervalPrimes n, Real.log n ≤ weight n := by
    apply sum_le_sum
    intro p h
    exact Real.log_le_log hq (by exact_mod_cast (in_interval.mp h).1.1.le)
  rw [sum_const,nsmul_eq_mul] at ha hb
  refine ⟨?_,by rwa [mul_comm]⟩
  rw [div_le_iff₀ (by positivity)]
  apply ha.trans
  change _ ≤ L n * _ * _
  exact le_of_eq (by field_simp)

theorem PNT.inputs (h : PNT) : PrimeAsymptotics := by
  have ht := band_weight h
  constructor
  · have hs := ht.div ((large.const_div_atTop (Real.log 2)).const_add 1)
      (by norm_num : (1:ℝ)+0 ≠ 0)
    rw [add_zero,div_one] at hs
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs ht
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Pi.div_apply,div_right_comm]
      exact div_le_div_of_nonneg_right (count_bounds hn).1 (Nat.cast_nonneg _)
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (count_bounds hn).2 (Nat.cast_nonneg _)
  have he := ht.add power_limit
  rw [add_zero] at he
  exact he.congr fun n => (mangoldt_eq n).symm

end
end Liouville.Mertens
