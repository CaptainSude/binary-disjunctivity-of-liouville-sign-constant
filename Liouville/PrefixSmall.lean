import Liouville.PrefixLog
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

theorem small_count (N : ℕ) (ht : 1 ≤ M) :
    ∑ m ∈ Ioc 0 N, (↑(min M (N/m)):ℝ) ≤ N*(1+Real.log M) := by
  let f := fun (_ d : ℕ) => if d ≤ M then (1:ℝ) else 0
  have he (m : ℕ) : (↑(min M (N/m)):ℝ) = ∑ d ∈ Ioc 0 (N/m), f m d := by
    have ha : (Ioc 0 (N/m)).filter (fun d => d ≤ M) = Ioc 0 (min M (N/m)) := by
      ext d
      simp only [mem_filter,mem_Ioc,le_min_iff]
      tauto
    simp only [f,← sum_filter,ha,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_one]
  simp_rw [he]
  rw [exchange f]
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic ht) (Nat.cast_nonneg N))
  rw [mul_sum]
  simp only [f,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_ite,mul_one,mul_zero,
    ← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := (Ioc 0 N).filter (fun d => d ≤ M))
    (t:=Ioc 0 M) (by
      intro d hd
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩)
    (fun d _ _ => by positivity))
  apply sum_le_sum
  intro d hd
  have hp := (mem_Ioc.mp (mem_filter.mp hd).1).1
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self N d

def errorTerm (χ : DirichletCharacter ℂ q) (v : ℝ) (b : ℂ) (n : ℕ) :=
  signed χ v n + b * plain χ v n

theorem crude (χ : DirichletCharacter ℂ q) (v : ℝ) {b : ℂ} (hb : ‖b‖ ≤ 1+Real.log M)
    (hn : N ≤ M) : ‖∑ n ∈ Ioc 0 N, errorTerm χ v b n‖ ≤ N*((1+Real.log M)*2) := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (by simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,le_refl] : ∑ _n ∈ Ioc 0 N, ((1+Real.log M)*2) ≤ N*((1+Real.log M)*2))
  apply sum_le_sum
  intro n h
  obtain ⟨ha,hl⟩ := mem_Ioc.mp h
  apply (norm_add_le _ _).trans
  rw [signed,norm_smul,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,norm_mul]
  rw [mul_two]
  apply add_le_add _ ((mul_le_of_le_one_right (norm_nonneg _) (plain_norm χ v n)).trans hb)
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_of_le_one_right vonMangoldt_nonneg (mode_norm χ v n)).trans
    (vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr (hl.trans hn))))
end
end Liouville.Prefix
