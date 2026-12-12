import Liouville.PrefixPowers
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

open Explicit DirichletBounds
variable {χ : DirichletCharacter ℂ q}

theorem Estimate.saving (h : Estimate χ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℝ, Real.log (2+|v|)^32 ≤ N →
      ‖partialSum (signed χ v) N + pole χ * main (N+1) v‖ ≤ ε*N := by
  obtain ⟨C,hc,ha⟩ := h
  have ht := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/32)).def zero_lt_one
  have hu := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)
  have hx : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
  have hd := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)
  filter_upwards [hx.eventually ha,hx.eventually ht,
    (hu.comp hx).eventually (eventually_ge_atTop (1+8*C)),
    (hd.comp hx).eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
    eventually_ge_atTop 1] with N hψ hl hb hs hn
  intro v hv
  let x : ℝ := N+1
  have hp : 1 ≤ x := by unfold x; simp
  have hq : x ≤ 2*N := by unfold x; linarith [show 1 ≤ (N:ℝ) by exact_mod_cast hn]
  change ‖Real.log x ^ (1:ℝ)‖ ≤ 1*‖x^((1:ℝ)/32)‖ at hl
  have hx' : 0 < x := by linarith
  simp only [Real.rpow_one,one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hp),
    abs_of_pos (show 0 < x^((1:ℝ)/32) by positivity)] at hl
  change x^(-(1/8:ℝ)) < ε/4 at hs
  have hw := Explicit.saving hc hp hl hb (hv.trans (show (N:ℝ) ≤ x by unfold x; simp))
  have ht := norm_sub_le (partialSum (signed χ v) N + psiSum χ x v)
    (psiSum χ x v - pole χ * main x v)
  rw [show ∀ a b c : ℂ, a+b-(b-c) = a+c by intros; ring] at ht
  have hj := hψ v
  change ‖psiSum χ x v - pole χ * main x v‖ ≤ C*x^((3:ℝ)/4)*(Real.log (x*(2+|v|)))^3 at hj
  have hm := signed_error χ v N
  change ‖partialSum (signed χ v) N + psiSum χ x v‖ ≤ 2*(Real.sqrt x*Real.log x) at hm
  apply ht.trans
  linarith only [hm,hj,hw,norm_nonneg (psiSum χ x v - pole χ * main x v),
    mul_le_mul_of_nonneg_left hs.le hx'.le,mul_le_mul_of_nonneg_right hq he.le]
end
end Liouville.Prefix
