import Liouville.Information

namespace Liouville
open Finset
noncomputable section

/-- A coupled window at accuracy ε. Y is the actual centered count indicator,
V the test before compression. A.Z is the independent comparison process. -/
structure Sample (cov ε : ℝ) where
  Ω : Type
  C : Type
  [fo : Fintype Ω]
  [fc : Fintype C]
  B : ℕ
  pos : 0 < B
  A : Block Ω C B
  Y : Ω → Fin B → ℝ
  V : Ω → Fin B → ℝ
  good : Ω → Prop
  [dec : DecidablePred good]
  bound : ∀ w i, |Y w i| ≤ 1
  agree : ∀ w, good w → ∀ i, Y w i = A.Z w i
  failure : (∑ w, A.μ w * (if good w then 0 else 1)) ≤ ε
  rounding : ∀ w i, |V w i - A.label (A.code w) i| ≤ ε
  entropy : A.cost ≤ ε * B
  translation : |cov - (∑ w, A.μ w * ∑ i, V w i * Y w i) / B| ≤ ε

namespace Sample
attribute [local instance] fo fc dec
variable {cov ε : ℝ} (S : Sample cov ε)

def bad (w : S.Ω) : ℝ := if S.good w then 0 else 1

theorem at_site (w : S.Ω) (i : Fin S.B) :
    |S.V w i * S.Y w i - S.A.label (S.A.code w) i * S.A.Z w i| ≤ ε + 2 * S.bad w := by
  let a := S.A.label (S.A.code w) i
  have hd : |S.Y w i - S.A.Z w i| ≤ 2 * S.bad w := by
    by_cases h : S.good w
    · simp [bad,h,S.agree w h i]
    · simp only [bad,if_neg h,mul_one]
      linarith [abs_sub (S.Y w i) (S.A.Z w i), S.bound w i, S.A.centeredBound w i]
  have h₁ : |(S.V w i - a) * S.Y w i| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (S.bound w i)).trans (S.rounding w i)
  have h₂ : |a * (S.Y w i - S.A.Z w i)| ≤ 2 * S.bad w := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (S.A.bound _ i)).trans hd
  change |S.V w i * S.Y w i - a * S.A.Z w i| ≤ _
  rw [show S.V w i * S.Y w i - a * S.A.Z w i =
    (S.V w i - a)*S.Y w i + a*(S.Y w i - S.A.Z w i) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem compare : |cov - S.A.score / S.B| ≤ 4*ε := by
  let f (w : S.Ω) := ∑ i, S.V w i * S.Y w i
  have hp : 0 < (S.B : ℝ) := by exact_mod_cast S.pos
  have h : |(∑ w, S.A.μ w * f w) - S.A.score| ≤ 3*ε*S.B := by
    unfold Block.score
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ w, (ε * S.A.μ w + 2 * (S.A.μ w * S.bad w)) * S.B := by
        apply Finset.sum_le_sum
        intro w _
        unfold f
        rw [← mul_sub, abs_mul, abs_of_nonneg (S.A.nonneg w), ← Finset.sum_sub_distrib]
        have hs := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (s := univ) (fun i _ => S.at_site w i))
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
        exact (mul_le_mul_of_nonneg_left hs (S.A.nonneg w)).trans (by apply le_of_eq; ring)
      _ ≤ _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          S.A.total]
        apply mul_le_mul_of_nonneg_right _ hp.le
        unfold bad
        linarith [S.failure]
  have hd : |(∑ w, S.A.μ w * f w) / S.B - S.A.score / S.B| ≤ 3*ε := by
    rwa [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact (abs_sub_le _ _ _).trans ((add_le_add S.translation hd).trans (by apply le_of_eq; ring))

end Sample

theorem independent_of_samples {cov : ℝ} (h : ∀ ε : ℝ, 0 < ε → Nonempty (Sample cov ε)) :
    cov = 0 := by
  apply Encoded.zero
  intro ε he
  obtain ⟨S⟩ := h (ε/4) (by positivity)
  refine ⟨S.Ω,S.C,S.fo,S.fc,S.B,S.A,S.pos,S.entropy.trans ?_,S.compare.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · linarith
end
end Liouville
