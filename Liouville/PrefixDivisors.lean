import Liouville.DirichletBridge
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

def lambda : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else sign n, by simp⟩

theorem at_pos (hn : N ≠ 0) : lambda N = sign N := if_neg hn

theorem mult : lambda.IsMultiplicative := by
  constructor
  · simp [at_pos,sign,Liouville.omega]
  intro a b _
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [at_pos (mul_ne_zero ha hb),at_pos ha,at_pos hb]
  simp only [sign,omega_mul ha hb,pow_add]

theorem alternating {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ i ∈ range (k+1), lambda (p^i) = (1+lambda (p^k))/2 := by
  induction k with
  | zero => simp [mult.1]
  | succ k ih =>
    have he : lambda (p^(k+1)) = -lambda (p^k) := by
      rw [pow_succ',at_pos (mul_ne_zero hp.ne_zero (pow_ne_zero _ hp.ne_zero))]
      rw [sign_prime_mul hp (pow_ne_zero _ hp.ne_zero),at_pos (pow_ne_zero _ hp.ne_zero)]
    rw [sum_range_succ,ih,he]
    ring

theorem divisor_bound (N : ℕ) : |∑ d ∈ N.divisors, sign d| ≤ 1 := by
  have he : ∑ d ∈ N.divisors, sign d = ((↑ζ : ArithmeticFunction ℝ)*lambda) N := by
    rw [coe_zeta_mul_apply]
    exact sum_congr rfl fun d hd => (at_pos (Nat.pos_of_mem_divisors hd).ne').symm
  rw [he]
  clear he
  induction N using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rw [coe_zeta_mul_apply,Nat.sum_divisors_prime_pow hp,alternating hp,
      at_pos (pow_ne_zero _ hp.ne_zero)]
    have hb : |sign (p^k)| = 1 := by simp [sign,abs_pow]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hb.le).1,(abs_le.mp hb.le).2]
  | coprime a b _ _ hab ha hb =>
    rw [(isMultiplicative_zeta.natCast.mul mult).map_mul_of_coprime hab,abs_mul]
    exact mul_le_one₀ ha (abs_nonneg _) hb
end
end Liouville.Prefix
