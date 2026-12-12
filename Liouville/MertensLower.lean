import Liouville.MertensUpper
namespace Liouville.Mertens
open Finset Residues Filter Topology
noncomputable section

def F (n : ℕ) := (L n + 2)/n
def loss (p : ℕ) := Real.log p / ((p:ℝ)*(p-1))

theorem loss_bound {p : ℕ} (hp : 2 ≤ p) : loss p ≤ F (p-1) - F p := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < (p:ℝ) := by linarith
  unfold loss F L
  rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  have he := log_ratio h₁ h₂
  have ht : Real.log p - Real.log ((p:ℝ)-1) ≤ 1 := by
    apply le_of_mul_le_mul_right _ h₁
    linarith
  field_simp
  linarith

theorem loss_sum {n : ℕ} (hn : 1 ≤ n) : ∑ p ∈ primes n, loss p ≤ 2 := by
  have hs : primes n ⊆ Ico 2 (n+1) := fun p h =>
    mem_Ico.mpr ⟨(mem h).two_le,mem_range.mp (mem_filter.mp h).1⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => by
    have ht : 2 ≤ (p:ℝ) := by exact_mod_cast (mem_Ico.mp hp).1
    have hl := Real.log_nonneg (show 1 ≤ (p:ℝ) by linarith)
    have he : 0 ≤ (p:ℝ)-1 := by linarith
    unfold loss
    positivity) (f := loss)).trans
  apply (sum_le_sum (fun p h => loss_bound (mem_Ico.mp h).1)).trans
  have he := sum_Ico_sub (fun p => - F (p-1)) (show 2 ≤ n+1 by omega)
  simp only [Nat.add_sub_cancel,sub_neg_eq_add,neg_add_eq_sub,Nat.reduceSub] at he
  have hf : 0 ≤ F n := by
    have hl : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn)
    unfold F; positivity
  have h₁ : F 1 = 2 := by norm_num [F,L]
  linarith

theorem count_hi {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n.factorial.factorization p:ℝ) * Real.log p ≤
    (n:ℝ)*(Real.log p/p+loss p) := by
  have ht := hp.two_le
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast ht
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < (p:ℝ) := by linarith
  have he : (n.factorial.factorization p:ℝ) ≤ n/((p:ℝ)-1) := by
    rw [le_div_iff₀ h₁,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ p)]
    exact_mod_cast (Nat.mul_le_mul_right (p-1) (Nat.factorization_factorial_le_div_pred hp n)).trans
      (Nat.div_mul_le_self _ _)
  apply (mul_le_mul_of_nonneg_right he (Real.log_nonneg (by linarith))).trans
  unfold loss
  exact le_of_eq (by field_simp; ring)

theorem lower {n : ℕ} (hn : 1 ≤ n) : -3 ≤ W n - L n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := sum_le_sum (s := primes n) fun p h => count_hi (mem h) n
  rw [← log_fact,← mul_sum,sum_add_distrib] at ht
  apply le_of_mul_le_mul_left _ hp
  unfold W
  linarith only [log_lo hn,ht,mul_le_mul_of_nonneg_left (loss_sum hn) hp.le]

end
end Liouville.Mertens
