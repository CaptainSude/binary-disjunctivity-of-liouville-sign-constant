import Liouville.PrefixSaving
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

theorem periodic_sum (g : ℕ → ℂ) (h : ∀ n, g (n+q) = g n)
    (hz : partialSum g q = 0) (N : ℕ) :
    partialSum g (N+q) = partialSum g N := by
  induction N with
  | zero => rw [zero_add,hz]; simp [partialSum]
  | succ n ih =>
    unfold partialSum at *
    rw [show n.succ+q = n+q+1 by omega,sum_Ioc_succ_top (Nat.zero_le (n+q)),
      sum_Ioc_succ_top (Nat.zero_le n),ih,show n+q+1 = n+1+q by omega,h]

theorem normalization (χ : DirichletCharacter ℂ q) (hq : 0 < q) :
    ∃ b : ℂ, b * (∑ n ∈ Ioc 0 q, χ n) = pole χ * q := by
  by_cases h : χ = 1
  · subst χ
    let S := ∑ n ∈ Ioc 0 q, (1 : DirichletCharacter ℂ q) n
    have hp : 0 < S.re := by
      unfold S
      rw [Complex.re_sum]
      apply sum_pos'
      · intro n _
        by_cases hn : IsUnit (n:ZMod q)
        · rw [MulChar.one_apply hn]
          simp
        rw [MulChar.map_nonunit _ hn]
        simp
      exact ⟨1,mem_Ioc.mpr ⟨one_pos,hq⟩,by simp⟩
    have hs : S ≠ 0 := by intro he; rw [he] at hp; simp at hp
    exact ⟨pole (1 : DirichletCharacter ℂ q) * q / S,div_mul_cancel₀ _ hs⟩
  exact ⟨0,by simp [pole,h]⟩

theorem periodic_error (χ : DirichletCharacter ℂ q) (hq : 0 < q) :
    ∃ b : ℂ, ∃ C : ℝ, ∀ N : ℕ,
      ‖b * partialSum (plain χ 0) N - pole χ * (N:ℂ)‖ ≤ C := by
  obtain ⟨b,hb⟩ := normalization χ hq
  let f (n : ℕ) := b * χ n - pole χ
  have hh (n : ℕ) : f (n+q) = f n := by simp [f]
  have he (n : ℕ) : partialSum f n = b * (∑ m ∈ Ioc 0 n, χ m) - pole χ * n := by
    simp only [partialSum,f,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ioc,
      Nat.sub_zero,mul_comm (n:ℂ)]
  have hz : partialSum f q = 0 := by rw [he,hb,sub_self]
  refine ⟨b,∑ n ∈ range q, ‖partialSum f n‖,?_⟩
  intro N
  have ha : partialSum (plain χ 0) N = ∑ m ∈ Ioc 0 N, χ m := by simp [partialSum,plain,twist]
  rw [ha,← he]
  clear ha
  induction N using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < q
    · exact single_le_sum (f:=fun m => ‖partialSum f m‖) (fun _ _ => norm_nonneg _) (mem_range.mpr hn)
    have ht := periodic_sum f hh hz (n-q)
    rw [Nat.sub_add_cancel (le_of_not_gt hn)] at ht
    rw [ht]
    exact ih (n-q) (by omega)
end
end Liouville.Prefix
