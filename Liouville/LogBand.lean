import Liouville.BandSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

def primesTo (x : ℝ) := (range (⌊x⌋₊+1)).filter Nat.Prime
def logBand (r : ℝ) := primesTo (r^8) \ primesTo (r^4)
def primeSum (x : ℝ) := ∑ p ∈ primesTo x, 1/(p:ℝ)

/-- Mertens' second theorem, with real cutoffs. -/
def MertensInput : Prop := ∃ c : ℝ,
  Tendsto (fun x => primeSum x - Real.log (Real.log x)) atTop (𝓝 c)

theorem primesTo_mem {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ primesTo x ↔ p.Prime ∧ (p:ℝ) ≤ x := by
  simp [primesTo,Nat.lt_succ_iff,Nat.le_floor_iff hx,and_comm]

theorem logBand_mem {p : ℕ} {r : ℝ} :
    p ∈ logBand r ↔ p.Prime ∧ r^4 < (p:ℝ) ∧ (p:ℝ) ≤ r^8 := by
  rw [logBand,mem_sdiff,primesTo_mem (by positivity),primesTo_mem (by positivity)]
  grind

def bandPrimes (r : ℝ) (i : logBand r) := i.val

theorem logBand_sum (r : ℝ) (hr : 1 < r) :
    reciprocal (bandPrimes r) = (primeSum (r^8) - Real.log (Real.log (r^8))) -
      (primeSum (r^4) - Real.log (Real.log (r^4))) + Real.log 2 := by
  have h : primesTo (r^4) ⊆ primesTo (r^8) := by
    intro p hp
    rw [primesTo_mem (by positivity)] at *
    exact ⟨hp.1,hp.2.trans (pow_le_pow_right₀ hr.le (by decide))⟩
  have hh : reciprocal (bandPrimes r) + primeSum (r^4) = primeSum (r^8) := by
    change (∑ i ∈ (logBand r).attach, 1/(i.val:ℝ)) + _ = _
    rw [sum_attach (logBand r) (fun p => 1/(p:ℝ))]
    exact sum_sdiff h
  have hp := Real.log_pos hr
  rw [Real.log_pow,Real.log_pow]
  have he : (↑(8:ℕ):ℝ) * Real.log r = 2 * ((↑(4:ℕ):ℝ)*Real.log r) := by norm_num; ring
  rw [he,Real.log_mul (by norm_num) (by positivity)]
  linarith

theorem logBand_limit (hm : MertensInput) :
    Tendsto (fun r => reciprocal (bandPrimes r)) atTop (𝓝 (Real.log 2)) := by
  obtain ⟨c,hc⟩ := hm
  have h := ((hc.comp (tendsto_pow_atTop (by decide : 8 ≠ 0))).sub
    (hc.comp (tendsto_pow_atTop (by decide : 4 ≠ 0)))).add_const (Real.log 2)
  rw [sub_self,zero_add] at h
  exact h.congr' ((eventually_gt_atTop 1).mono fun r hr => (logBand_sum r hr).symm)

theorem log_two_bounds : 1/2 < Real.log 2 ∧ Real.log 2 < 3/4 := by
  constructor
  · have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    linarith
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 35/32) (by norm_num)
  have ht := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < (35/32)^8)
  rw [Real.log_pow] at ht
  norm_num at ht
  linarith

theorem logBand_size (hm : MertensInput) (j : ℕ) :
    ∀ᶠ r in atTop, BandSize (bandPrimes r) ⌊r⌋₊ j := by
  have h := tendsto_order.mp (logBand_limit hm)
  filter_upwards [h.1 (1/2) (by linarith [log_two_bounds.1]),
    h.2 (3/4) (by linarith [log_two_bounds.2]),eventually_ge_atTop (2:ℝ),
    (tendsto_nat_floor_atTop (α := ℝ)).eventually (eventually_ge_atTop (4*j))] with r hl hu hr hj
  refine ⟨Nat.le_floor (by norm_num; exact hr),hj,?_,hl.le,hu.le⟩
  intro i
  have h1 : (⌊r⌋₊:ℝ)^3 ≤ (i.val:ℝ) :=
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith : 0 ≤ r)) 3).trans
      ((pow_le_pow_right₀ (by linarith : 1 ≤ r) (by decide : 3 ≤ 4)).trans
        (logBand_mem.mp i.property).2.1.le)
  unfold bandPrimes
  exact_mod_cast h1

end
end Liouville.Residues
