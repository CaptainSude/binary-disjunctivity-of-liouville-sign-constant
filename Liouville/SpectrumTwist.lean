import Liouville.SpectrumBridge
namespace Liouville.Spectrum
open Collision Filter Topology Finset
noncomputable section

def spacing : ℝ := Real.pi/16
theorem spacing_pos : 0 < spacing := by unfold spacing; positivity

def twist (p : ℕ) (v : ℝ) := Complex.exp (Complex.I * v * (Real.log p : ℂ))

theorem sample (p : ℕ) (k : ℤ) : phase p k = twist p (spacing*k) := by
  unfold phase twist spacing
  congr 1
  push_cast
  ring

theorem sampled_bound (k : ℤ) :
    1/(1+|spacing*k|) ≤ (1+1/spacing)/den k := by
  have hp := spacing_pos
  rw [abs_mul,abs_of_pos hp,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,den]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg spacing) (Nat.cast_nonneg (α := ℝ) k.natAbs)]

theorem frequency_range {Y : ℝ} (hy : 1 ≤ Y) (D : ℕ) {k : ℤ}
    (hk : k.natAbs ≤ cutoff Y D) :
    |spacing*k| ≤ (513*spacing)*Y^(D*4+1) := by
  have hp := spacing_pos
  have hy' : 0 < Y := by linarith
  have he : (k.natAbs:ℝ) ≤ 512*(Y^D)^4*Y+1 :=
    (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one (by positivity)).le
  rw [abs_mul,abs_of_pos hp,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,
    mul_comm 513,mul_assoc spacing]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have ht := one_le_pow₀ hy (n := D*4+1)
  rw [pow_succ,pow_mul] at ht ⊢
  linarith

def TwistEstimate (Q : Finset ℕ) (Y P C c : ℝ) (D : ℕ) :=
  ∀ v : ℝ, |v| ≤ (513*spacing)*Y^(D*4+1) →
    ‖∑ p ∈ Q, twist p v‖ / (Q.card:ℝ) ≤ C*(1/(1+|v|)+P^(-c))

theorem from_twists {A : Mesh} {G : Graph A} {D : ℕ} {C c : ℝ} (hy : 1 ≤ A.Y)
    (hc : 0 < C) (h : TwistEstimate G.band A.Y G.P C c D) :
    PrimeBound G D (C*(1+1/spacing)) (C*G.P^(-c)) := by
  intro k hk
  simp only [amplitude,sample]
  apply (h _ (frequency_range hy D hk)).trans
  rw [mul_add,mul_div_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sampled_bound k) hc.le) _
end
end Liouville.Spectrum
