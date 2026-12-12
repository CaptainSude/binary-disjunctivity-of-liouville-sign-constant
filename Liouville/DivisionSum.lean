import Liouville.DivisionScale
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

def downSum {I : Type} [Fintype I] (p : I → ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ i, liftDiv (p i) f n

def down (a : ℝ) (x j : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  downSum (bandPrimes (radius a x)) f n / ((j:ℝ)+1)

theorem mean_terms {I : Type} [Fintype I] (p : I → ℕ) (f : ℕ → ℝ) (x j : ℕ) :
    meanOn x (fun t => downSum p f t * indicator p (j+1) t) =
    ∑ i, meanOn x (oneTerm p i j f) := by
  unfold meanOn weightedSum oneTerm downSum
  simp only [sum_mul,mul_sum,← sum_div]
  rw [sum_comm]

def bandMass (a : ℝ) (x : ℕ) := reciprocal (bandPrimes (radius a x))

theorem prime_change {a : ℝ} {x : ℕ} (hx : 2 ≤ x) (hr : 0 < radius a x)
    (i : logBand (radius a x)) (j : ℕ) {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) :
    |meanOn x (oneTerm (bandPrimes (radius a x)) i j f) - 1/(i.val:ℝ)*countMoment a j x f| ≤
      1/(i.val:ℝ)*divisionCost a x := by
  let p := bandPrimes (radius a x)
  have hpos (i : logBand (radius a x)) : 0 < p i := (logBand_mem.mp i.property).1.pos
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have hp : 0 < (p i:ℝ) := by exact_mod_cast hpos i
  have hb := logBand_mem.mp i.property
  have hs := term_error hx hpos (band_coprime _) i j hf
  change |meanOn x (oneTerm p i j f) - 1/(p i:ℝ)*countMoment a j x f| ≤
    1/(p i:ℝ)*divisionCost a x
  have H : |(p i:ℝ)*meanOn x (oneTerm p i j f) - countMoment a j x f| ≤ divisionCost a x :=
    hs.trans (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb.2.2 (by norm_num : (0:ℝ) ≤ 2)) hm.le)
      (add_le_add_right (one_div_le_one_div_of_le (by positivity) hb.2.1.le) _))
  have h := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 1/(p i:ℝ))
  rwa [← abs_of_pos (show 0 < 1/(p i:ℝ) by positivity),← abs_mul,mul_sub,
    ← mul_assoc,one_div_mul_cancel hp.ne',one_mul,abs_of_pos (by positivity : 0 < 1/(p i:ℝ))] at h

theorem division_sum {a : ℝ} {x : ℕ} (hx : 2 ≤ x) (hr : 0 < radius a x)
    (j : ℕ) {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) :
    |((j:ℝ)+1)*countMoment a (j+1) x (down a x j f) - bandMass a x * countMoment a j x f| ≤
      bandMass a x * divisionCost a x := by
  let p := bandPrimes (radius a x)
  have he : ((j:ℝ)+1)*countMoment a (j+1) x (down a x j f) =
      ∑ i, meanOn x (oneTerm p i j f) := by
    rw [countMoment,← mean_mul,← mean_terms]
    congr 1
    funext n
    unfold down
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : (j:ℝ)+1 ≠ 0)]
  rw [he,bandMass,reciprocal,sum_mul,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  exact prime_change hx hr i j hf

end
end Liouville.Residues
