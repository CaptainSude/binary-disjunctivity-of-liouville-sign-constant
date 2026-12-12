import Liouville.LaunchBase

namespace Liouville.Launch
open Filter Sliding
noncomputable section

/-- A tenth-power restriction on p gives room for both the factor four
and the rounding in the base point of the smaller interval. -/
theorem base_square {X : ℕ} {p : ℝ} (hx : 256 ≤ X) (hp : 1 ≤ p) (h : p^10 ≤ X) :
    X ≤ (base X p)^2 ∧ base X p ≤ X := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hx' : (256:ℝ) ≤ X := by exact_mod_cast hx
  have hs : 64*p^2 ≤ X := by
    rcases le_total p 2 with hu|hu
    · have := pow_le_pow_left₀ hp'.le hu 2
      linarith only [this,hx']
    have h₂ : 64 ≤ p^8 := by
      have h₈ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu 8
      linarith only [h₈]
    exact (mul_le_mul_of_nonneg_right h₂ (sq_nonneg p)).trans
      (by rw [← pow_add]; exact h)
  have hl : 16*p ≤ (X:ℝ)/(4*p) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs]
  have hf : (X:ℝ)/(4*p) < (base X p:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : 8*p ≤ (base X p:ℝ) := by linarith only [hf,hl,hp]
  have hb' : 1 ≤ (base X p:ℝ) := by linarith only [hb,hp]
  have hu : (X:ℝ) ≤ (base X p:ℝ)^2 := by
    calc
      _ ≤ ((base X p:ℝ)+1)*(4*p) := ((div_lt_iff₀ (by positivity)).mp hf).le
      _ ≤ (2*(base X p:ℝ))*(4*p) :=
        mul_le_mul_of_nonneg_right (by linarith only [hb']) (by positivity)
      _ = (base X p:ℝ)*(8*p) := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  have hv : (base X p:ℝ) ≤ (X:ℝ) :=
    (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/(4*p))).trans
      (div_le_self (Nat.cast_nonneg _) (by linarith only [hp]))
  exact ⟨by exact_mod_cast hu,by exact_mod_cast hv⟩

theorem span_square {H : ℕ} {p : ℝ} (hh : 5 ≤ H) (hp : 1 ≤ p) (h : p^10 ≤ H) :
    H ≤ (span H p)^2 ∧ span H p ≤ H^2 := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hh' : (5:ℝ) ≤ H := by exact_mod_cast hh
  have ht : p ≤ (H:ℝ)/p := by
    rw [le_div_iff₀ hp',← sq]
    exact (pow_le_pow_right₀ hp (by decide : 2 ≤ 10)).trans h
  have hl := Nat.le_ceil (2*((H:ℝ)/p))
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*((H:ℝ)/p))
  have hs : (H:ℝ)/p ≤ (span H p:ℝ) := by
    unfold span
    push_cast
    linarith only [hl,ht,hp]
  have hr : (H:ℝ) ≤ (span H p:ℝ)^2 := by
    rw [sq]
    exact (div_mul_cancel₀ (H:ℝ) hp'.ne').symm.le.trans
      (mul_le_mul hs (ht.trans hs) hp'.le (Nat.cast_nonneg _))
  have hv : (span H p:ℝ) ≤ (H:ℝ)^2 := by
    unfold span
    push_cast
    have ht' := div_le_self (Nat.cast_nonneg (α:=ℝ) H) hp
    nlinarith only [hh',hu,ht',mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α:=ℝ) H)]
  exact ⟨by exact_mod_cast hr,by exact_mod_cast hv⟩

private theorem grows_of_square {X Y : ℕ → ℕ} (hx : Tendsto X atTop atTop)
    (h : ∀ᶠ i in atTop, X i ≤ Y i ^ 2) : Tendsto Y atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [h,hx.eventually (eventually_ge_atTop (k^2))] with i hi hk
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (hk.trans hi)

/-- Passing to a fixed dyadic multiple of the divided base and to the
rounded cell span preserves both logarithmic scale conditions. -/
theorem smaller {U : Sliding.Scales} {φ : ℕ → ℕ} {p : ℕ → ℝ}
    (ht : Tendsto φ atTop atTop)
    (hp : ∀ᶠ i in atTop, 1 ≤ p i ∧ (p i)^10 ≤ U.H (φ i)) (s : ℕ) :
    ∃ V : Sliding.Scales, V.X = (fun i => 2^s * base (U.X (φ i)) (p i)) ∧
      V.H = (fun i => span (U.H (φ i)) (p i)) := by
  let A : Scales := ⟨U.X ∘ φ,U.H ∘ φ,U.large.comp ht,U.long.comp ht,
    U.short.comp ht,U.lower.comp ht⟩
  let X i := 2^s * base (A.X i) (p i)
  let H i := span (A.H i) (p i)
  have hc : ∀ᶠ i in atTop, A.X i ≤ X i ^ 2 ∧ X i ≤ A.X i ^ 2 ∧
      A.H i ≤ H i ^ 2 ∧ H i ≤ A.H i ^ 2 := by
    filter_upwards [hp,A.eventually_le,A.large.eventually (eventually_ge_atTop 256),
      A.large.eventually (eventually_ge_atTop (2^s)),A.long.eventually (eventually_ge_atTop 5)]
      with i hp' hu hx hs hh
    have h₁ := base_square hx hp'.1 (hp'.2.trans (Nat.cast_le.mpr hu))
    refine ⟨h₁.1.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by positivity)) _),
      ?_,span_square hh hp'.1 hp'.2⟩
    rw [sq]
    exact Nat.mul_le_mul hs h₁.2
  have hx := grows_of_square (Y:=X) A.large (hc.mono (fun _ hi => hi.1))
  have hh := grows_of_square (Y:=H) A.long (hc.mono (fun _ hi => hi.2.2.1))
  exact ⟨A.transfer X H hx hh hc,rfl,rfl⟩

end
end Liouville.Launch
