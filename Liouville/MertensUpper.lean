import Liouville.MertensFact
namespace Liouville.Mertens
open Finset Residues Filter Topology
noncomputable section

theorem theta (n : ℕ) : ∑ p ∈ primes n, Real.log p ≤ (n:ℝ)*Real.log 4 := by
  have h := Real.log_le_log (show 0 < (primorial n:ℝ) by exact_mod_cast primorial_pos n)
    (show (primorial n:ℝ) ≤ (4:ℝ)^n by exact_mod_cast primorial_le_4_pow n)
  rw [Real.log_pow,primorial,Nat.cast_prod,Real.log_prod _ _
    (fun p hp => by exact_mod_cast (mem (n := n) hp).ne_zero)] at h
  exact h

theorem count_lo {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n:ℝ)/p ≤ n.factorial.factorization p + (1:ℝ) := by
  have he : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n+2 by omega)]
    simpa using single_le_sum (f := fun i => n/p^i) (s := Ico 1 (Nat.log p n+2))
      (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by omega⟩ : 1 ∈ Ico 1 (Nat.log p n+2))
  rw [div_le_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ)),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n hp.pos).le.trans
    (Nat.mul_le_mul_left p (Nat.add_le_add_right he 1))

theorem upper {n : ℕ} (hn : 1 ≤ n) : W n - L n ≤ Real.log 4 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (n:ℝ)*W n ≤ Real.log (n.factorial:ℝ) + ∑ p ∈ primes n, Real.log p := by
    rw [W,mul_sum,log_fact,← sum_add_distrib]
    apply sum_le_sum
    intro p h
    have ht := mul_le_mul_of_nonneg_right (count_lo (mem h) n)
      (Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (mem h).pos))
    convert ht using 1 <;> ring
  apply le_of_mul_le_mul_left _ hp
  linarith [log_hi n,theta n]

end
end Liouville.Mertens
