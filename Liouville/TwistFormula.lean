import Liouville.TwistAbel
namespace Liouville.Explicit
open Finset Filter Topology Spectrum
noncomputable section

def below (x : ℝ) := (Residues.primesTo x).filter fun p : ℕ => (p:ℝ) < x

theorem mem_below {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ below x ↔ p.Prime ∧ (p:ℝ) < x := by
  rw [below,mem_filter,Residues.primesTo_mem hx]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩

def term (v : ℝ) (p : ℕ) : ℂ := Real.log p • twist p v
def theta (x v : ℝ) := ∑ p ∈ below x, term v p
def main (x v : ℝ) : ℂ := x * Complex.exp (Complex.I*v*(Real.log x:ℂ)) / (1+Complex.I*v)

def Formula := ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ v : ℝ,
  (Real.log (2+|v|))^d ≤ x → ‖theta x v - main x v‖ ≤ x*x^(-c)

theorem main_norm {x : ℝ} (hx : 0 ≤ x) (v : ℝ) :
    ‖main x v‖ ≤ 2*x*(1/(1+|v|)) := by
  have hr := Complex.abs_re_le_norm (1+Complex.I*v)
  have hi := Complex.abs_im_le_norm (1+Complex.I*v)
  simp at hr hi
  have he : 1+|v| ≤ 2*‖1+Complex.I*v‖ := by linarith
  have hp : 0 < ‖1+Complex.I*v‖ := by linarith [abs_nonneg v]
  rw [main,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,Complex.norm_exp]
  simp
  rw [← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity)]
  linarith [mul_le_mul_of_nonneg_left he hx]

theorem prefix_bound {P x v c : ℝ} (hp : 0 < P) (hl : P ≤ x) (hu : x ≤ 2*P) (hc : 0 < c)
    (he : ‖theta x v - main x v‖ ≤ x*x^(-c)) :
    ‖theta x v‖ ≤ 4*P*(1/(1+|v|)+P^(-c)) := by
  have hx := hp.trans_le hl
  have hd := Real.rpow_le_rpow_of_nonpos hp hl (neg_nonpos.mpr hc.le)
  have ht := norm_le_norm_sub_add (theta x v) (main x v)
  linarith only [ht,he,main_norm hx.le v,
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/(1+|v|)),
    mul_le_mul_of_nonneg_left hd hx.le,
    mul_le_mul_of_nonneg_right (show x ≤ 4*P by linarith) (by positivity : 0 ≤ P^(-c))]

end
end Liouville.Explicit
