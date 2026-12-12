import Liouville.CubeSample

namespace Liouville.Residues
open Finset
noncomputable section

structure ProbMean (Z : Type) where
  E : (Z → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ {f g}, (∀ z, f z ≤ g z) → E f ≤ E g
  one : E (fun _ => 1) = 1

namespace ProbMean
variable {Z : Type} (M : ProbMean Z)

theorem constant (c : ℝ) : M.E (fun _ => c) = c := by
  simpa [M.one,Pi.smul_def] using M.E.map_smul c (fun _ => (1:ℝ))

theorem cs (a b : Z → ℝ) (ha : ∀ z, |a z| ≤ 1) :
    M.E (fun z => a z * b z)^2 ≤ M.E (fun z => b z * b z) := by
  let c := M.E (fun z => a z * b z)
  have h : M.E ((2*c) • (fun z => a z*b z) - (fun _ => c^2)) ≤
      M.E (fun z => b z * b z) := by
    apply M.mono
    intro z
    change 2*c*(a z*b z) - c^2 ≤ b z * b z
    have hb : (a z)^2 ≤ 1 := by nlinarith [ha z,abs_nonneg (a z),sq_abs (a z)]
    nlinarith [sq_nonneg (b z - c*a z), mul_le_mul_of_nonneg_left hb (sq_nonneg c)]
  rw [map_sub,map_smul,M.constant,smul_eq_mul] at h
  unfold c at h
  linarith

theorem expand {N : ℕ} (a : Z → ℝ) (ha : ∀ z, |a z| ≤ 1)
    (b : Fin N → Z → ℝ) :
    (∑ i, M.E (fun z => a z*b i z))^2 ≤ ∑ i, ∑ j, M.E (fun z => b i z*b j z) := by
  have h := M.cs a (fun z => ∑ i, b i z) ha
  have e : (fun z => a z * ∑ i, b i z) = ∑ i, (fun z => a z * b i z) := by
    funext z
    simp [sum_apply,mul_sum]
  have f : (fun z => (∑ i, b i z)*(∑ j, b j z)) =
      ∑ i, ∑ j, (fun z => b i z * b j z) := by
    funext z
    simp [sum_apply,sum_mul,mul_sum]
    rw [sum_comm]
  simpa only [e,f,map_sum] using h

theorem discard {N : ℕ} {ε c : ℝ} (he : 0 < ε) (hN : 8/ε^2 < (N:ℝ))
    (a : Z → ℝ) (b : Fin N → Z → ℝ)
    (ha : ∀ z, |a z| ≤ 1) (hb : ∀ i z, |b i z| ≤ 1)
    (near : ∀ i, |M.E (fun z => a z * b i z) - c| < ε/2)
    (off : ∀ i j, i ≠ j → |M.E (fun z => b i z*b j z)| < ε^2/8) :
    |c| < ε := by
  have hu (i j : Fin N) : M.E (fun z => b i z*b j z) ≤
      ε^2/8 + (if i = j then 1 else 0) := by
    by_cases h : i = j
    · subst j
      have hl := M.mono (g := fun _ => 1) (f := fun z => b i z*b i z)
        (fun z => (le_abs_self _).trans (small_mul (hb _ _) (hb _ _)))
      rw [M.one] at hl
      rw [if_pos rfl]
      linarith [sq_nonneg ε]
    · rw [if_neg h,add_zero]
      exact (le_abs_self _).trans (off i j h).le
  let s := ∑ i, M.E (fun z => a z*b i z)
  have hsum := (M.expand a ha b).trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hu i j)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,if_true] at hsum
  have hpos : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have hs : |s - N*c| ≤ N*(ε/2) := by
    have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
      (fun i _ => (near i).le))
    simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,s] using ht
  by_contra! h
  have hl : N*(ε/2) ≤ |s| := by
    have h1 := abs_sub_abs_le_abs_sub (N*c) s
    rw [abs_sub_comm,abs_mul,abs_of_pos hpos] at h1
    linarith [mul_le_mul_of_nonneg_left h hpos.le]
  have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (N:ℝ)*(ε/2) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hl (abs_nonneg s)
  have h4 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hN) hpos
  change s^2 ≤ _ at hsum
  linarith [sq_abs s]

end ProbMean
end
end Liouville.Residues
