import Liouville.BlockMass
namespace Liouville.Interval
open Fit Finset
noncomputable section
variable {d K H N p : ℕ} {C ε δ : ℝ}

def massCost (d : ℕ) (C : ℝ) := ((2:ℝ)^(d+1)+1)*C^(2^d)

theorem block_budget (hd : 0 < δ) (hc : 0 ≤ C)
    (hk : (boundaryCost d:ℝ) * C ≤ δ*K) (hn : K*H ≤ 2*N)
    (hs : 2*δ*2^(d+1) ≤ ε)
    (S : Finset (BlockPoint (d+1) K)) (hb : S.card ≤ boundaryCost d * K^d)
    (F : BlockPoint (d+1) K → ℝ) (hf : ∀ b, |F b| ≤ C*(H:ℝ)^(d+1))
    (hg : ∀ b ∉ S, |F b| ≤ δ*(H:ℝ)^(d+1)) :
    |∑ b, F b| ≤ ε*(N:ℝ)^(d+1) := by
  classical
  have ha (b) : |F b| ≤ δ*(H:ℝ)^(d+1) +
      (if b ∈ S then C*(H:ℝ)^(d+1) else 0) := by
    by_cases h : b ∈ S
    · rw [if_pos h]
      exact (hf b).trans (le_add_of_nonneg_left (by positivity))
    rw [if_neg h,add_zero]
    exact hg b h
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun b _ => ha b)).trans
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul]
  simp only [BlockPoint,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have hcard : (S.card:ℝ)*C ≤ δ*(K:ℝ)^(d+1) := by
    have hh : (S.card:ℝ) ≤ (boundaryCost d:ℝ)*K^d := by exact_mod_cast hb
    apply (mul_le_mul_of_nonneg_right hh hc).trans
    rw [mul_right_comm,pow_succ,← mul_assoc, mul_right_comm δ]
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  have hsize : ((K:ℝ)*H)^(d+1) ≤ (2*(N:ℝ))^(d+1) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
  calc
    _ ≤ 2*δ*((K:ℝ)*H)^(d+1) := by
      rw [mul_pow]
      linarith only [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (H:ℝ)^(d+1))]
    _ ≤ 2*δ*(2*(N:ℝ))^(d+1) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ ≤ _ := by rw [mul_pow,← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem block_sizes (hk : 0 < K) (hn : K*K ≤ N) :
    (K-1)*(N/K+1) ≤ N ∧ N ≤ K*(N/K+1) ∧ K*(N/K+1) ≤ 2*N := by
  have h := (Nat.le_div_iff_mul_le hk).mpr hn
  have hs := Nat.mul_div_le N K
  have ht := Nat.lt_mul_div_succ N hk
  have hu := Nat.le_mul_of_pos_left K hk
  refine ⟨?_,ht.le,?_⟩
  · rw [Nat.sub_mul,one_mul,Nat.mul_succ]
    omega
  rw [Nat.mul_succ]
  omega

end
end Liouville.Interval
