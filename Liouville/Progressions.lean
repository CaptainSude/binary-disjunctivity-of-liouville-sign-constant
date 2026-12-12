import Liouville.Shift
namespace Liouville.Residues
open Finset
noncomputable section

/-- Independent step and harmonic origin. The finite row index may
carry extra information in addition to the progression itself. -/
structure ProgressionLaw {m k : ℕ} (x : ℕ) (wt : Fin m → ℝ)
    (site : Fin m → Fin k → ℕ) (slack : ℝ) where
  positive : 0 < mass x (x^2)
  steps : ℕ
  q : Fin steps → ℕ
  prob : Fin steps → ℝ
  nn : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1
  law : ∀ F : (Fin k → ℕ) → ℝ, ∑ r, wt r * F (site r) =
    ∑ t, prob t * (weightedSum x (x^2) (fun n => F (fun i => n+i.val*q t)) / mass x (x^2))
  budget : ∀ t, ∑ i : Fin k, (1/((x:ℝ)+1)) * ((2*(i.val*q t):ℕ):ℝ) ≤ mass x (x^2)*slack

theorem ProgressionLaw.bound {m k x : ℕ} {wt : Fin m → ℝ}
    {site : Fin m → Fin k → ℕ} {slack : ℝ} (P : ProgressionLaw x wt site slack)
    (f : ℕ → ℝ) (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 1) :
    ∑ r, wt r * (∑ i, f (site r i)) ≤
      k * (weightedSum x (x^2) f / mass x (x^2)) + slack := by
  have h (t : Fin P.steps) : weightedSum x (x^2) (fun n => ∑ i : Fin k, f (n+i.val*P.q t))
      / mass x (x^2) ≤ k * (weightedSum x (x^2) f / mass x (x^2)) + slack := by
    have hb (n) : |f n| ≤ 1 := by rw [abs_of_nonneg (hf n).1]; exact (hf n).2
    have hs := sum_le_sum (s := univ) fun (i : Fin k) _ =>
      (abs_le.mp (shift_bound f hb x (x^2) (i.val*P.q t))).2
    have hl := hs.trans (P.budget t)
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    apply (div_le_iff₀ P.positive).mpr
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ P.positive.ne']
    unfold weightedSum at *
    simp only [mul_sum]
    rw [sum_comm]
    simp only [mul_sum] at hl
    linarith
  rw [P.law (fun z => ∑ i, f (z i))]
  refine (sum_le_sum (s := univ) (fun t _ => mul_le_mul_of_nonneg_left (h t) (P.nn t))).trans_eq ?_
  rw [← sum_mul,P.total,one_mul]

end
end Liouville.Residues
