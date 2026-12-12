import Liouville.CoeffIntegral

namespace Liouville.Coeff
open Finset Filter Polynomial
noncomputable section
variable {N b : ℕ} {α : Type} {V : ℕ → Finset α} {a : Field α}

theorem scaled_integral_coeff {p : ℝ[X]} (hd : p.natDegree ≤ N)
    (hi : ∀ z : ℤ, Near b 0 (p.eval (z:ℝ))) :
    ∀ j, Near (N.factorial*b) 0 (p.coeff j) := by
  have hp : (C (b:ℝ)*p).natDegree ≤ N := (natDegree_C_mul_le _ _).trans hd
  have hv (z : ℤ) : ∃ w : ℤ, (C (b:ℝ)*p).eval (z:ℝ) = w := by
    rw [eval_mul,eval_C]
    exact near_zero_iff.mp (hi z)
  intro j
  obtain ⟨w,hw⟩ := near_zero_iff.mp (integral_coeff_factorial hp hv j)
  rw [coeff_C_mul,← mul_assoc,← Nat.cast_mul] at hw
  exact near_zero_iff.mpr ⟨w,hw⟩

theorem Level.fixed_of_values (h : Level V N a)
    (hv : ∀ᶠ i in atTop, ∀ x ∈ V i, ∀ z : ℤ, Near b 0 ((a i x).eval (z:ℝ))) :
    Fixed (N.factorial*b) V a := by
  intro j
  filter_upwards [h,hv] with i hd he x hx
  exact scaled_integral_coeff (hd x hx) (he x hx) j

theorem Level.fixed_of_integral (h : Level V N a)
    (hv : ∀ᶠ i in atTop, ∀ x ∈ V i, ∀ z : ℤ, ∃ w : ℤ, (a i x).eval (z:ℝ) = w) :
    Fixed N.factorial V a := by
  intro j
  filter_upwards [h,hv] with i hd he x hx
  exact integral_coeff_factorial (hd x hx) (he x hx) j

end
end Liouville.Coeff
