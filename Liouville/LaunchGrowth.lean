import Liouville.LaunchBase
namespace Liouville.Launch
open Filter Topology Sliding
noncomputable section
variable {U : Scales} {φ : ℕ → ℕ} {X H : ℕ} {p : ℝ}

theorem prime_power (h : 0 < H) (h1 : 1 ≤ p) (h2 : p ≤ (H:ℝ)^(1/10:ℝ)) :
    p^10 ≤ H := by
  refine (pow_le_pow_left₀ (zero_le_one.trans h1) h2 10).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (H:ℝ))]
  norm_num

theorem prime_limits (h : 100 ≤ H) (h1 : 1 ≤ p) (h2 : p^10 ≤ H) :
    10 ≤ (H:ℝ)/p ∧ p^3 ≤ (H:ℝ)^3 ∧ p^10 ≤ length H := by
  have hp := zero_lt_one.trans_le h1
  have hh : (100:ℝ) ≤ H := by exact_mod_cast h
  have hs : p^2 ≤ H := (pow_le_pow_right₀ h1 (by decide : 2 ≤ 10)).trans h2
  have ht : p ≤ (H:ℝ) := by nlinarith only [h1,hs]
  refine ⟨(le_div_iff₀ hp).mpr ?_,pow_le_pow_left₀ hp.le ht 3,?_⟩
  · rcases le_total p 10 with hl|hl
    · linarith only [hl,hh]
    linarith only [mul_le_mul_of_nonneg_right hl hp.le,hs]
  unfold length
  linarith only [h2,hh]

private theorem window_power (ht : Tendsto φ atTop atTop) :
    ∀ᶠ i in atTop, (100:ℝ) ≤ U.H (φ i) ∧ (U.H (φ i):ℝ)^3 ≤ size (U.X (φ i)) (U.H (φ i)) := by
  filter_upwards [(U.large.comp ht).eventually (eventually_gt_atTop 1),
    (U.long.comp ht).eventually (eventually_ge_atTop 100),
    (U.short.comp ht).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/5))]
      with i hx hh hs
  let X := U.X (φ i)
  let H := U.H (φ i)
  have hX : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X from hx)
  have hH : (100:ℝ) ≤ H := by exact_mod_cast (show 100 ≤ H from hh)
  have hp : 0 < (X:ℝ) := zero_lt_one.trans hX
  have hq : 0 < (H:ℝ) := by linarith only [hH]
  have hu : (H:ℝ)^5 ≤ X := by
    change Real.log H / Real.log X < 1/5 at hs
    rw [div_lt_iff₀ (Real.log_pos hX)] at hs
    rw [← Real.log_le_log_iff (by positivity) hp,Real.log_pow]
    norm_num
    linarith only [hs]
  refine ⟨hH,?_⟩
  change (H:ℝ)^3 ≤ (X:ℝ)/(100*H)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_right hH (show (0:ℝ) ≤ (H:ℝ)^4 by positivity)]

private theorem round_size (hH : (100:ℝ) ≤ H) (hs : (H:ℝ)^3 ≤ size X H) :
    (height X H:ℝ) ≤ X ∧ (height X H:ℝ)*H ≤ X ∧ (X:ℝ) ≤ 100*height X H*H ∧
    size X H ≤ height X H ∧ (height X H:ℝ) ≤ 2*size X H ∧ (H:ℝ)^3 ≤ height X H := by
  have hp : 0 < (H:ℝ) := by linarith
  have h1 : 1 ≤ (H:ℝ) := by linarith
  have h2 := (one_le_pow₀ h1).trans hs
  have hl : size X H ≤ (height X H:ℝ) := Nat.le_ceil _
  have hr : (height X H:ℝ) < size X H + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans h2)
  have hv : (height X H:ℝ) ≤ 2*size X H := by linarith only [hr,h2]
  have he : size X H*(100*H) = (X:ℝ) := div_mul_cancel₀ _ (by positivity : (100:ℝ)*H ≠ 0)
  have hm : (height X H:ℝ)*H ≤ X := by
    linarith only [he,mul_le_mul_of_nonneg_right hv hp.le, Nat.cast_nonneg (α:=ℝ) X]
  refine ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) h1).trans hm,hm,?_,hl,hv,hs.trans hl⟩
  linarith only [he,mul_le_mul_of_nonneg_right hl hp.le]

theorem sizes (ht : Tendsto φ atTop atTop) :
    Tendsto (fun i => size (U.X (φ i)) (U.H (φ i))) atTop atTop ∧
    Tendsto (fun i => (height (U.X (φ i)) (U.H (φ i)):ℝ)) atTop atTop ∧
    ∀ᶠ i in atTop, let X := U.X (φ i); let H := U.H (φ i)
      (height X H:ℝ) ≤ X ∧ (height X H:ℝ)*H ≤ X ∧ (X:ℝ) ≤ 100*height X H*H ∧
      size X H ≤ height X H ∧ (height X H:ℝ) ≤ 2*size X H ∧ (H:ℝ)^3 ≤ height X H := by
  have hh : Tendsto (fun i => (U.H (φ i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (U.long.comp ht)
  have h := window_power (U:=U) ht
  have hs := tendsto_atTop_mono' _ (h.mono (fun _ hi => hi.2))
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hh)
  exact ⟨hs,tendsto_atTop_mono' _ (Eventually.of_forall fun _ => Nat.le_ceil _) hs,
    h.mono fun _ hi => round_size hi.1 hi.2⟩
end
end Liouville.Launch
