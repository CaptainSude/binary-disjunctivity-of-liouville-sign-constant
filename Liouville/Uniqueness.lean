import Liouville.Basis

namespace Liouville.Subgrid
open Finset
noncomputable section
variable {k d : ℕ}

def doubleAt (j : Fin k) (x : Fin k → ℕ) (i : Fin k) :=
  (if i = j then 2 else 1) * x i

theorem eigen (m : Multi k d) (j : Fin k) (x : Fin k → ℕ) :
    monomial m (fun i => doubleAt j x i) =
      2^(m j).val * monomial m (fun i => x i) := by
  unfold monomial doubleAt
  simp only [Nat.cast_mul,mul_pow,prod_mul_distrib]
  congr 1
  rw [prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

/-- Kill one unwanted monomial at a time by doubling a coordinate where
its exponent differs from the target. No interpolation library is needed. -/
theorem isolate_coefficient (a : Multi k d) (s : Finset (Multi k d)) (ha : a ∈ s)
    (x : Multi k d → ℝ)
    (h : ∀ z : Fin k → ℕ, ∑ m ∈ s, x m * monomial m (fun i => z i) = 0) :
    x a = 0 := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hs : ∀ m ∈ s, m = a
    · have he := h (fun _ => 1)
      rw [sum_eq_single_of_mem a ha (fun m hm hn => (hn (hs m hm)).elim)] at he
      simpa [monomial] using he
    push_neg at hs
    obtain ⟨m,hm,hne⟩ := hs
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    let y (b : Multi k d) := ((2:ℝ)^(b j).val - 2^(m j).val) * x b
    have hh (z : Fin k → ℕ) :
        ∑ b ∈ s.erase m, y b * monomial b (fun i => z i) = 0 := by
      have he : ∑ b ∈ s, y b * monomial b (fun i => z i) =
          (∑ b ∈ s, x b * monomial b (fun i => doubleAt j z i)) -
            2^(m j).val * ∑ b ∈ s, x b * monomial b (fun i => z i) := by
        rw [mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro b _
        rw [eigen]
        unfold y
        ring
      rw [h,h,mul_zero,sub_zero,← sum_erase_add _ _ hm] at he
      simpa only [show y m = 0 by simp [y],zero_mul,add_zero] using he
    have hy := ih (s.erase m) (erase_ssubset hm) (mem_erase.mpr ⟨hne.symm,ha⟩) y hh
    have hpow : (2:ℝ)^(a j).val ≠ 2^(m j).val := by
      intro he
      exact hj (Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective he.symm))
    exact (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hpow)

theorem unique_coefficients {x y : Multi k d → ℝ}
    (h : ∀ z : Fin k → ℕ, (∑ a, x a * monomial a (fun i => z i)) =
      ∑ a, y a * monomial a (fun i => z i)) : x = y := by
  funext a
  apply sub_eq_zero.mp
  apply isolate_coefficient a univ (mem_univ _) (fun b => x b - y b)
  intro z
  simp only [sub_mul,sum_sub_distrib,h z,sub_self]
end
end Liouville.Subgrid
