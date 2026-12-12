import Liouville.MellinSplit
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

open Sieve Sliding Filter

def PrimeInput := ∀ (q : ℕ), 0 < q → ∀ χ : DirichletCharacter ℂ q,
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Scales) (D : ℕ) (a δ : ℝ), 0 < a → a < 1/4 → 0 < δ →
    ∀ᶠ i in atTop, ∀ Q ∈ menu (whole (A.H i) a (1/4)),
      ∀ j : ℕ, (∀ p : ℕ, p ∈ Q ↔ Nat.Prime p ∧ 2^j ≤ p ∧ p < 2^(j+1)) →
      ∀ w : ℝ, |w| ≤ (A.X i:ℝ)^D →
      ‖poly χ Q w‖ ≤ (↑(2^j:ℕ):ℝ)*mass Q*(C*weight w+δ)

def LongInput := ∀ (q : ℕ), 0 < q → ∀ χ : DirichletCharacter ℂ q,
  ∀ (D : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ J : ℕ, 0 < J → J^4 ≤ X →
    ∀ w : ℝ, |w| ≤ (X:ℝ)^D → ‖poly χ (mids X J) w‖ ≤ δ*X/J

theorem band_size {Q : Finset ℕ} {a : ℝ} {j : ℕ} (h : Q ∈ menu (whole H a (1/4)))
    (hj : ∀ p : ℕ, p ∈ Q ↔ Nat.Prime p ∧ 2^j ≤ p ∧ p < 2^(j+1)) :
    (2^j)^4 ≤ H := by
  classical
  have hn : Q.Nonempty := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨p,hp⟩ := hn
  have hw : p ∈ (menu (whole H a (1/4))).biUnion id := mem_biUnion.mpr ⟨Q,h,hp⟩
  rw [menu_union] at hw
  have he := (pool_mem.mp (mem_filter.mp hw).1).2.2
  have hb := pow_le_pow_left₀ (by positivity) he 4
  rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/4*(↑(4:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one] at hb
  exact (Nat.pow_le_pow_left ((hj p).mp hp).2.1 4).trans (by exact_mod_cast hb)

theorem freq {v : ℝ} {D : ℕ} {k : ℤ} (hx : 1+spacing ≤ (X:ℝ))
    (hv : |v| ≤ (X:ℝ)^D) (hk : k.natAbs ≤ X^3) :
    |v-spacing*k| ≤ (X:ℝ)^(D+4) := by
  have hp := spacing_pos
  have ho : 1 ≤ (X:ℝ) := by linarith
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hp,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have ht : (k.natAbs:ℝ) ≤ (X:ℝ)^3 := by exact_mod_cast hk
  have h₁ := pow_le_pow_right₀ ho (show D ≤ D+3 by omega)
  have h₂ := pow_le_pow_right₀ ho (show 3 ≤ D+3 by omega)
  rw [show D+4 = D+3+1 by omega,pow_succ]
  linarith only [hv,h₁,mul_le_mul_of_nonneg_left (ht.trans h₂) hp.le,
    mul_le_mul_of_nonneg_left hx (show 0 ≤ (X:ℝ)^(D+3) by positivity)]

end
end Liouville.Mellin
