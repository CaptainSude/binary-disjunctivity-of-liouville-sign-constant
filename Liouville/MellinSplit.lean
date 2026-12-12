import Liouville.MellinWeights
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

open Sieve
variable {J : ℕ} {C δ : ℝ}
theorem split_bound (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ)
    (hx : 0 < X) (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hj : 0 < J) (hc : 0 ≤ C) (k : ℤ)
    (hp : ‖poly χ Q (v-spacing*k)‖ ≤ J*mass Q*(C*weight (v-spacing*k)+δ))
    (hl : ‖poly χ (mids X J) (v-spacing*k)‖ ≤ δ*X/J) :
    term χ v Q X H J u k ≤ 2*(C*δ*(H*mass Q))^2 * weight (v-spacing*k)^2 +
      2*(δ*J*mass Q)^2 * term χ v {1} X H J u k := by
  let a := ‖Spectrum.coeff (kernel X H u) k‖
  let b := ‖poly χ (mids X J) (v-spacing*k)‖
  let w := weight (v-spacing*k)
  have hw : 0 ≤ w := by unfold w weight; positivity
  have hm := mass_nonneg Q
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have he : a * ‖poly χ Q (v-spacing*k)‖ * b ≤ C*δ*(H*mass Q)*w + δ*J*mass Q*a*b := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha) hb).trans
    have ht : a*b ≤ (H:ℝ)/X * (δ*X/J) :=
      mul_le_mul (window_bound hh hu k).1 hl hb (by positivity)
    have hs := mul_le_mul_of_nonneg_right ht (show 0 ≤ J*mass Q*C*w by positivity)
    have hr : (H:ℝ)/X * (δ*X/J) * (J*mass Q*C*w) = C*δ*(H*mass Q)*w := by
      field_simp
    rw [hr] at hs
    change a * (J*mass Q*(C*w+δ))*b ≤ _
    linarith only [hs]
  have ht := pow_le_pow_left₀ (by positivity) he 2
  simp only [term,single_poly,norm_one,one_pow,one_mul]
  change a^2 * (_ * b^2) ≤ 2*(C*δ*(H*mass Q))^2*w^2 + 2*(δ*J*mass Q)^2*(a^2*b^2)
  linarith only [ht,sq_nonneg (C*δ*(H*mass Q)*w - δ*J*mass Q*a*b)]

theorem combined (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ)
    (hx : 0 < X) (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hj : 0 < J) (hhj : J ≤ H) (hc : 0 ≤ C) (S : Finset ℤ)
    (hp : ∀ k ∈ S, ‖poly χ Q (v-spacing*k)‖ ≤ J*mass Q*(C*weight (v-spacing*k)+δ))
    (hl : ∀ k ∈ S, ‖poly χ (mids X J) (v-spacing*k)‖ ≤ δ*X/J) :
    ∑ k ∈ S, term χ v Q X H J u k ≤ (8*C^2*cost^2+50)*δ^2*(H*mass Q)^2 := by
  apply (sum_le_sum fun k hk => split_bound χ v Q hx hh hu hj hc k (hp k hk) (hl k hk)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left (weights v S) (by positivity))
    (mul_le_mul_of_nonneg_left (single_sum χ v hx hh hu hj hhj S) (by positivity))).trans
  apply le_of_eq
  field_simp
  ring

end
end Liouville.Mellin
