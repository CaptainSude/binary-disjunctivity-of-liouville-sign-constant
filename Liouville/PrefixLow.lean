import Liouville.PrefixPeriod
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

open Explicit
variable {χ : DirichletCharacter ℂ q}

theorem Estimate.zero (h : Estimate χ) (hq : 0 < q) :
    ∃ b : ℂ, Vanishes (errorTerm χ 0 b) := by
  obtain ⟨b,C,hc⟩ := periodic_error χ hq
  refine ⟨b,?_⟩
  intro δ hd
  filter_upwards [h.saving (half_pos hd),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (Real.log (2+|(0:ℝ)|)^32)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop ((C+1)/(δ/2)))] with n hs hn ht
  have hh := hs 0 hn
  rw [show main ((n:ℝ)+1) 0 = (n:ℂ)+1 by simp [main]] at hh
  have he : partialSum (errorTerm χ 0 b) n =
      (partialSum (signed χ 0) n + pole χ * ((n:ℂ)+1)) +
      (b * partialSum (plain χ 0) n - pole χ * (n:ℂ)) - pole χ := by
    simp only [partialSum,errorTerm,sum_add_distrib,← mul_sum]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (pole_bound χ)).trans
  change (C+1)/(δ/2) ≤ (n:ℝ) at ht
  linarith only [hh,hc n,(div_le_iff₀ (half_pos hd)).mp ht]

theorem low {b : ℂ} (hb : Vanishes (errorTerm χ 0 b)) {B : ℝ}
    (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℝ, |v| ≤ B →
      ‖partialSum (errorTerm χ v b) N‖ ≤ ε*N := by
  filter_upwards [hb.uniform hB he] with n h
  intro v hv
  have heq : errorTerm χ v b = fun m => twist m v * errorTerm χ 0 b m := by
    funext m
    simp only [errorTerm,signed,mode,wave,plain,Complex.real_smul,
      show twist m 0 = 1 by simp [twist]]
    ring
  rw [heq]
  exact h v hv
end
end Liouville.Prefix
