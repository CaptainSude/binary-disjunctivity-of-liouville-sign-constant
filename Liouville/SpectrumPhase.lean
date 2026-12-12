import Liouville.SpectrumProfile
namespace Liouville.Spectrum
open MeasureTheory Collision AddCircle
open scoped ComplexConjugate
noncomputable section
variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
theorem character (x y : AddCircle T) (k : ℤ) :
    fourier k (x+y) = fourier k x * fourier k y := by
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add]
  rfl

omit hT in
theorem character_sub (x y : AddCircle T) (k : ℤ) :
    fourier k (x-y) = fourier k x * conj (fourier k y) := by
  rw [sub_eq_add_neg,character,← fourier_neg]
  simp only [fourier_apply,neg_zsmul,zsmul_neg]

theorem translated {V : Set (AddCircle T)} (hv : MeasurableSet V) (h : AddCircle T) (k : ℤ) :
    coeff (slide V h) k = fourier k h * coeff V k := by
  rw [coeff,coeff,← integral_const_mul,← set_shift hv h (fun t => fourier k h * fourier (-k) t)]
  apply integral_congr_ae
  filter_upwards with t
  rw [character,mul_left_comm,← fourier_add,add_neg_cancel,fourier_zero,mul_one]

def phase (p : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k * (Real.log p : ℂ) / 32)

omit hT in
theorem phase_eq {Y : ℝ} (hy : 0 < Y) (ht : T = 32*Y) (p : ℕ) (k : ℤ) :
    fourier k ((Y*Real.log p : ℝ) : AddCircle T) = phase p k := by
  rw [fourier_coe_apply,phase,ht]
  congr 1
  push_cast
  have hn : (Y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp

theorem phase_norm (p : ℕ) (k : ℤ) : ‖phase p k‖ = 1 := by
  rw [← phase_eq (T := 32) zero_lt_one (by norm_num),fourier_apply,Circle.norm_coe]

omit hT in
theorem shift_phase {Y : ℝ} (hy : 0 < Y) (ht : T = 32*Y) {p q : ℕ}
    (hp : 0 < (p:ℝ)) (hq : 0 < (q:ℝ)) (k : ℤ) :
    fourier k (Collision.shift Y (p,q) : AddCircle T) = phase p k * conj (phase q k) := by
  simp only [Collision.shift,Real.log_div hp.ne' hq.ne',mul_sub,AddCircle.coe_sub,character_sub,phase_eq hy ht]
end
end Liouville.Spectrum
