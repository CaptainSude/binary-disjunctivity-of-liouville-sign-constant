import Liouville.TowerSeries
namespace Liouville.Tower
open Filter
noncomputable section
variable {Y : ℕ → ℕ} {P : ℕ → ℝ} {Q : ℕ → Finset ℕ} {v : ℝ}

/-- Number of lifting iterations at physical scale Y. -/
def height (Y : ℕ) := (Nat.log 2 Y + 1)^2

theorem height_pos (Y : ℕ) : 0 < height Y := by unfold height; positivity

theorem height_power (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) (s : ℕ) :
    ∀ᶠ i in atTop, (Y i)^s ≤ 2^height (Y i) := by
  filter_upwards [hy.eventually (eventually_ge_atTop (↑(2^s:ℕ)))] with i hi
  have hb := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^s ≤ Y i by exact_mod_cast hi)
  apply Series.power le_rfl
  rw [height,sq]
  exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le hb)

private theorem height_log {y : ℕ} (hy : 1 ≤ y) (hl : 1 ≤ Real.log y)
    (hh : 1/Real.log 2 + 1 ≤ Real.log y) :
    (height y:ℝ) ≤ (Real.log y)^4 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (2:ℝ)^(Nat.log 2 y) ≤ y := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : y ≠ 0)
  have ht := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at ht
  have hm : (Nat.log 2 y:ℝ) + 1 ≤ (Real.log y)^2 := by
    calc
      _ ≤ Real.log y / Real.log 2 + Real.log y :=
        add_le_add ((le_div_iff₀ h₂).mpr ht) hl
      _ = Real.log y * (1/Real.log 2 + 1) := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left hh (by linarith)
  unfold height
  push_cast
  rw [show 4 = 2*2 by rfl, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hm _

theorem height_small (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hb : Spectrum.Bands (fun i => (Y i:ℝ)) P Q) (hv : 0 < v) (r : ℕ) (c : ℝ) :
    ∀ᶠ i in atTop, c*(height (Y i):ℝ)^r ≤ (P i)^v := by
  obtain ⟨l,hv'⟩ := exists_nat_gt (1/v)
  have hl : 0 < (l:ℝ) := (by positivity : 0 < 1/v).trans hv'
  have hl' : 0 < l := by exact_mod_cast hl
  have hex : 1 ≤ v*l := by rw [mul_comm]; exact ((div_lt_iff₀ hv).mp hv').le
  have hg := Real.tendsto_log_atTop.comp hy
  filter_upwards [hy.eventually (eventually_ge_atTop 1),hg.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop (1/Real.log 2 + 1)),
    hg.eventually (eventually_ge_atTop c),hb.1.eventually (eventually_ge_atTop 1),
    hb.2.1 ((4*r+1)*l)] with i hi hu hw hc hp hd
  have hll : 1 ≤ Real.log (Y i) := hu
  have hn : 0 ≤ Real.log (Y i) := zero_le_one.trans hll
  have hq : 0 ≤ P i := zero_le_one.trans hp
  have hm := height_log (show 1 ≤ Y i by exact_mod_cast hi) hll hw
  calc
    _ ≤ Real.log (Y i)*(height (Y i):ℝ)^r :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ Real.log (Y i)*((Real.log (Y i))^4)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) hn
    _ = (Real.log (Y i))^(4*r+1) := by rw [pow_succ _ (4*r),pow_mul,mul_comm]
    _ ≤ (P i)^v := by
      apply le_of_pow_le_pow_left₀ hl'.ne' (Real.rpow_nonneg hq _)
      rw [← pow_mul,← Real.rpow_mul_natCast hq]
      exact hd.trans (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hp hex)
end
end Liouville.Tower
