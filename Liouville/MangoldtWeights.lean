import Liouville.ReducedMixture
import Mathlib.NumberTheory.VonMangoldt

namespace Liouville.Residues.Cyclic
open Filter Topology Finset ArithmeticFunction
noncomputable section

def mangoldt (M q : ℕ) := vonMangoldt (M+1+q) / (M:ℝ)

def PrimeAsymptotics : Prop :=
  Tendsto (fun M : ℕ => Real.log M * (intervalPrimes M).card / M) atTop (𝓝 1) ∧
  Tendsto (fun M : ℕ => ∑ q ∈ range M, mangoldt M q) atTop (𝓝 1)

variable {M : ℕ} {δ : ℝ}

theorem normalize_error {a b : ℕ → ℝ} (ha : ∑ q ∈ range M, a q = 1)
    (hb : ∑ q ∈ range M, b q ≤ 1+δ) (hn : ∀ q, 0 ≤ a q) (hd : 0 ≤ δ)
    (hl : ∀ q ∈ range M, (1-δ)*a q ≤ b q) :
    ∑ q ∈ range M, |a q - b q| ≤ 3*δ := by
  have h (q : ℕ) (hq : q ∈ range M) : |a q - b q| ≤ b q - a q + 2*δ*a q := by
    rw [abs_le]
    constructor <;> linarith [hl q hq,mul_nonneg hd (hn q)]
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,ha] at hh
  linarith

theorem mangoldt_lower (hm : 0 < M) (hp : 0 < (intervalPrimes M).card)
    (hl : 1-δ ≤ Real.log M * (intervalPrimes M).card / M) (q : ℕ) :
    (1-δ)*primeWeight M q ≤ mangoldt M q := by
  have hc : 0 < ((intervalPrimes M).card:ℝ) := by exact_mod_cast hp
  unfold primeWeight mangoldt
  split
  next h =>
    rw [vonMangoldt_apply_prime h,← mul_div_assoc,mul_one,div_le_iff₀ hc,div_mul_eq_mul_div]
    refine hl.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hc.le) (by positivity))
    exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : M ≤ M+1+q))
  next =>
    rw [mul_zero]
    exact div_nonneg vonMangoldt_nonneg (by positivity)

theorem mangoldt_error (pnt : PrimeAsymptotics) (hd : 0 < δ) :
    ∀ᶠ M in atTop, 0 < (intervalPrimes M).card →
      ∑ q ∈ range M, |primeWeight M q - mangoldt M q| ≤ δ := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp pnt.1).1 (1-δ/3) (by linarith),
    (tendsto_order.mp pnt.2).2 (1+δ/3) (by linarith)] with M hm hl hu hp
  have hn (q : ℕ) : 0 ≤ primeWeight M q := by unfold primeWeight; split <;> positivity
  have h := normalize_error (prime_total hp) hu.le hn (by positivity)
    (fun q _ => mangoldt_lower hm hp hl.le q)
  linarith

end
end Liouville.Residues.Cyclic
