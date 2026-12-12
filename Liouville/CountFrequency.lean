import Liouville.LogSeed
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

theorem count_frequency {I : Type} [Fintype I] [DecidableEq I] (p : I → ℕ)
    (hp : ∀ i, 0 < p i) (hc : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (j x : ℕ) (hx : 2 ≤ x) :
    |meanOn x (indicator p j) - rowMean p j 0| ≤ 2*(1/((x:ℝ)+1)*(∏ i, p i : ℕ)) := by
  let P := ∏ i, p i
  have h := harmonic_count hp hc j x (x^2)
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  rw [meanOn,div_sub' hm.ne',abs_div,abs_of_pos hm,div_le_iff₀ hm]
  apply h.trans
  change _ ≤ 2*(1/((x:ℝ)+1)*P)*mass x (x^2)
  nlinarith [mul_nonneg (by positivity : 0 ≤ 1/((x:ℝ)+1)*(P:ℝ))
    (sub_nonneg.mpr (harm_lower hx))]

def fraction (a : ℝ) (j x : ℕ) := meanOn x (indicator (bandPrimes (radius a x)) j)
def independent (a : ℝ) (j x : ℕ) := rowMean (bandPrimes (radius a x)) j 0

theorem frequency_error {a : ℝ} (hu : 8*a < 1) (j : ℕ) :
    Tendsto (fun x => fraction a j x - independent a j x) atTop (𝓝 0) := by
  have h := (band_period hu).const_mul 2
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto
    (fun x : ℕ => -(2*(1/((x:ℝ)+1)*(bandProduct (radius a x):ℝ)))) atTop (𝓝 0) by
      simpa using h.neg) h
  all_goals
    filter_upwards [eventually_ge_atTop 2] with x hx
    have e := abs_le.mp (count_frequency (bandPrimes (radius a x))
      (fun i => (logBand_mem.mp i.property).1.pos)
      (fun i k h => (Nat.coprime_primes (logBand_mem.mp i.property).1
        (logBand_mem.mp k.property).1).mpr (fun he => h (Subtype.ext he))) j x hx)
    first | exact e.1 | exact e.2

def logFamily (hm : MertensInput) {a : ℝ} (ha : 0 < a)
    {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) : Family (Real.log 2) where
  index n := ↥(logBand (radius a (X n)))
  moduli n := bandPrimes (radius a (X n))
  pos _ i := (logBand_mem.mp i.property).1.pos
  δ n := 1/((radius a (X n))^4+1) * 2
  small n i := by
    have ht := (logBand_mem.mp i.property).2.1
    have hp : (1:ℝ) ≤ i.val := by exact_mod_cast (logBand_mem.mp i.property).1.pos
    unfold bandPrimes
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  vanishes := by
    have h := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp ((radius_grows ha).comp hx)
    have hg : Tendsto (fun n => radius a (X n)^4 + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) h
    have ht : Tendsto (fun n => 1/(radius a (X n)^4 + 1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg
    simpa only [zero_mul] using ht.mul_const 2
  total := (logBand_limit hm).comp ((radius_grows ha).comp hx)

theorem independent_limit (hm : MertensInput) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Tendsto (independent a j) atTop (𝓝 (poisson (Real.log 2) j)) :=
  (logFamily hm ha (X := id) tendsto_id).limit j

theorem fraction_limit (hm : MertensInput) {a : ℝ} (ha : 0 < a) (hu : 8*a < 1) (j : ℕ) :
    Tendsto (fraction a j) atTop (𝓝 (poisson (Real.log 2) j)) := by
  simpa using (frequency_error hu j).add (independent_limit hm ha j)

end
end Liouville.Residues
