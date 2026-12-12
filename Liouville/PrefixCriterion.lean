import Liouville.PrefixCutoff
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

def Approximation (χ : DirichletCharacter ℂ q) :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ v : ℝ, ∃ b : ℂ, ‖b‖ ≤ C ∧
    ∀ y : ℕ, R ≤ y → Real.log (2+|v|)^32 ≤ y →
      ‖∑ n ∈ Ioc 0 y, errorTerm χ v b n‖ ≤ ε*y

theorem prefix_input (h : ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, Approximation χ) :
    PrefixInput := by
  intro q hq χ D ε he
  obtain ⟨C,hC⟩ := h q hq χ
  obtain ⟨R,hr⟩ := hC (ε/4) (by positivity)
  have hx := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := Real.tendsto_log_atTop.comp hx
  filter_upwards [(hl.comp growth).eventually (eventually_ge_atTop C),growth.eventually (eventually_ge_atTop R),growth.eventually (eventually_ge_atTop 1),
    small_cost he,eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (Real.log (2+1)+(D:ℝ)))] with N hc hn ht hs hp hu hv
  intro v hw
  obtain ⟨b,hb,h⟩ := hr v
  have hf : Real.log (2+|v|)^32 ≤ cutoff N :=
    (Explicit.freq zero_lt_one (by exact_mod_cast hp) hv hu
      (by simpa using hw : |v| ≤ 1*(N:ℝ)^D)).trans (Nat.le_ceil _)
  have ha := reduction χ v (hb.trans (hc.trans (le_add_of_nonneg_left zero_le_one))) hp ht (by positivity : 0 < ε/4)
    (fun y hy => h y (hn.trans hy) (hf.trans (Nat.cast_le.mpr hy)))
  change 1 ≤ Real.log N at hu
  apply le_of_mul_le_mul_left _ (show 0 < Real.log N by linarith)
  exact ha.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)).trans (le_of_eq (by ring)))
end
end Liouville.Prefix
