import Liouville.MellinParseval
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

theorem shifted (χ : DirichletCharacter ℂ q) (p : ℕ) (v w : ℝ) :
    mode χ v p * twist p w = mode χ (v+w) p := by
  unfold mode wave twist
  rw [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  ring

theorem phases (hx : 0 < X) (hp : 0 < p) (hm : 0 < m) (k : ℤ) :
    fourier k (-(pos X (p*m) : Torus)) =
      twist X (spacing*k) * twist p (-(spacing*k)) * twist m (-(spacing*k)) := by
  rw [← AddCircle.coe_neg,fourier_coe_apply,pos,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  unfold twist spacing
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

def poly (χ : DirichletCharacter ℂ q) (Q : Finset ℕ) (w : ℝ) := ∑ p ∈ Q, mode χ w p

theorem product (χ : DirichletCharacter ℂ q) (v : ℝ) {Q : Finset ℕ} {J : ℕ}
    (hx : 0 < X) (hq : ∀ p ∈ Q, 0 < p) (H : ℕ) (u : ℝ) (k : ℤ) :
    fourierCoeff (signal χ v Q X H J u) k =
    twist X (spacing*k) * Spectrum.coeff (kernel X H u) k *
      (poly χ Q (v-spacing*k)*poly χ (mids X J) (v-spacing*k)) := by
  rw [transform,poly,poly,sum_mul,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [phases hx (hq p hp) (mem_Ioc.mp (mem_filter.mp hm).1).1,sub_eq_add_neg,← shifted,← shifted χ m]
  ring

def spectral (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ) (X H J : ℕ) (u : ℝ) :=
  ∑' k : ℤ, ‖Spectrum.coeff (kernel X H u) k‖^2 *
    (‖poly χ Q (v-spacing*k)‖^2 * ‖poly χ (mids X J) (v-spacing*k)‖^2)

theorem spectral_eq (χ : DirichletCharacter ℂ q) (v : ℝ) {Q : Finset ℕ} {J : ℕ}
    (hx : 0 < X) (hq : ∀ p ∈ Q, 0 < p) (H : ℕ) (u : ℝ) :
    (∫ s, ‖signal χ v Q X H J u s‖^2 ∂haarAddCircle) = spectral χ v Q X H J u := by
  rw [parseval (signal_lp _ _ _ _ _ _ _),spectral]
  apply tsum_congr
  intro k
  have ht : ‖twist X (spacing*k)‖ = 1 := by rw [← sample,phase_norm]
  rw [product χ v hx hq,norm_mul,norm_mul,norm_mul,ht,one_mul,mul_pow,mul_pow]

end
end Liouville.Mellin
