import Liouville.SpectrumRanges
import Liouville.MangoldtWeights
namespace Liouville.Tower
open Filter Topology Finset Residues Residues.Cyclic
noncomputable section

/-- The upper endpoint of the integer dyadic interval is composite.
Thus taking the floor costs no primes in this direction. -/
theorem floor_band_subset {x : ℝ} {Q : Finset ℕ} (hx : 2 ≤ x)
    (hq : ∀ p : ℕ, p ∈ Q ↔ Nat.Prime p ∧ x ≤ p ∧ (p:ℝ) < 2*x) :
    intervalPrimes ⌊x⌋₊ ⊆ Q := by
  intro p hp
  obtain ⟨⟨hl,hu⟩,hprime⟩ := in_interval.mp hp
  have hx' : 0 ≤ x := by linarith
  have hm : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hne : p ≠ 2*⌊x⌋₊ := by
    intro he
    rw [he] at hprime
    exact Nat.not_prime_mul (by norm_num) (by omega) hprime
  have hu' : (p:ℝ) < 2*(⌊x⌋₊:ℝ) := by exact_mod_cast lt_of_le_of_ne hu hne
  exact (hq p).mpr ⟨hprime,((Nat.floor_lt hx').mp hl).le,
    hu'.trans_le (mul_le_mul_of_nonneg_left (Nat.floor_le hx') (by norm_num))⟩

theorem floor_band_count (pnt : PrimeAsymptotics) (e : ℝ) (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, x^(1-e) ≤ ((intervalPrimes ⌊x⌋₊).card:ℝ) := by
  have ht := pnt.1.comp (tendsto_nat_floor_atTop (α:=ℝ))
  have hl := (isLittleO_log_rpow_atTop he).def (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop 2,hl,
    ht.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with x hx hl hc
  have hp : 0 < x := by linarith
  have hm' : 0 < (⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
  change (1:ℝ)/2 < Real.log ⌊x⌋₊ * (intervalPrimes ⌊x⌋₊).card / (⌊x⌋₊:ℝ) at hc
  rw [lt_div_iff₀ hm'] at hc
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (show 1 ≤ x by linarith)),
    abs_of_pos (show 0 < x^e by positivity)] at hl
  have hu := (Real.log_le_log hm' (Nat.floor_le hp.le)).trans hl
  have hh : x^e * x^(1-e) = x := by
    rw [← Real.rpow_add hp,add_sub_cancel,Real.rpow_one]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < x^e)
  rw [hh]
  linarith only [hx,Nat.lt_floor_add_one x,hc,
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (intervalPrimes ⌊x⌋₊).card)]

variable {Y P : ℕ → ℝ} {Q : ℕ → Finset ℕ}

theorem band_card_power (pnt : PrimeAsymptotics) (h : Spectrum.Bands Y P Q)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ i in atTop, (P i)^(1-e) ≤ ((Q i).card:ℝ) := by
  filter_upwards [h.1.eventually (floor_band_count pnt e he),
    h.1.eventually (eventually_ge_atTop 2), h.2.2] with i hi hp hq
  exact hi.trans (Nat.cast_le.mpr (card_le_card (floor_band_subset hp hq)))

theorem band_card (pnt : PrimeAsymptotics) (h : Spectrum.Bands Y P Q) :
    ∀ᶠ i in atTop, (P i)^(1/2:ℝ) ≤ ((Q i).card:ℝ) := by
  simpa only [show (1:ℝ)-1/2 = 1/2 by norm_num] using
    band_card_power pnt h (1/2) (by norm_num)

end
end Liouville.Tower
