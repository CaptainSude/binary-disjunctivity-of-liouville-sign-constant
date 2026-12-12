import Liouville.DoubleWindow
import Liouville.MixedDivision
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section
variable {a : ℝ} {x : ℕ}

def twoRow (a : ℝ) (x : ℕ) (f : ℕ → ℝ) (i l : Band a x) (t : ℕ) :=
  f (i.val*t) * f (l.val*t)

def twoLift (a : ℝ) (x : ℕ) (f : ℕ → ℝ) (i l : Band a x) (t : ℕ) :=
  liftDiv i.val f t * liftDiv l.val f t

def weightPair (a : ℝ) (x : ℕ) (i l : Band a x) := 1/((i.val*l.val:ℕ):ℝ)

def offMoment (a : ℝ) (x j : ℕ) (f : ℕ → ℝ) :=
  ∑ i : Band a x, ∑ l ∈ univ.erase i, countMoment a (j+2) x (twoLift a x f i l)

def offRow (a : ℝ) (x : ℕ) (f : ℕ → ℝ) :=
  ∑ i : Band a x, ∑ l ∈ univ.erase i, weightPair a x i l * meanOn x (twoRow a x f i l)

theorem two_unit {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) (i l : Band a x) (t : ℕ) :
    |twoRow a x f i l t| ≤ 1 := by
  unfold twoRow
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hf _)

theorem pair_change (hx : 2 ≤ x) (hr : 0 < radius a x) (j : ℕ)
    {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) {i l : Band a x} (hil : i ≠ l) :
    |countMoment a (j+2) x (twoLift a x f i l) -
      weightPair a x i l * countMoment a j x (twoRow a x f i l)| ≤
      weightPair a x i l * (2*divisionCost a x) := by
  let p := bandPrimes (radius a x)
  have hp (u : Band a x) : 0 < p u := (logBand_mem.mp u.property).1.pos
  have h := pair_error hx hp (band_coprime _) hil j (two_unit hf i l)
  have hc : twoLift a x f i l = liftDiv (p i*p l) (twoRow a x f i l) :=
    funext fun t => lift_product hp (band_coprime _ i l hil) f t
  rw [hc]
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have h₁ (u : Band a x) : 2*p u / mass x (x^2) + (1/(p u:ℝ)+2/mass x (x^2)) ≤
      divisionCost a x := by
    obtain ⟨_,hl,hu⟩ := logBand_mem.mp u.property
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu
      (by norm_num : (0:ℝ) ≤ 2)) hm.le)
      (add_le_add_right (one_div_le_one_div_of_le (by positivity) hl.le) _)
  have hb := h.trans (show _ ≤ 2*divisionCost a x by
    rw [mul_add,add_div]
    linarith [h₁ i,h₁ l])
  have hpos : 0 < ((p i*p l:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hp i) (hp l)
  have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1/((p i*p l:ℕ):ℝ))
  rw [← abs_of_nonneg (by positivity : 0 ≤ 1/((p i*p l:ℕ):ℝ)),← abs_mul,mul_sub,
    ← mul_assoc,one_div_mul_cancel hpos.ne',one_mul,abs_of_nonneg (by positivity :
      0 ≤ 1/((p i*p l:ℕ):ℝ))] at hmul
  exact hmul

theorem pair_weights (a : ℝ) (x : ℕ) :
    (∑ i : Band a x, ∑ l ∈ univ.erase i, weightPair a x i l) ≤ (bandMass a x)^2 := by
  unfold bandMass reciprocal
  rw [sq,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
    (fun _ _ _ => by unfold weightPair; positivity)) ?_
  apply sum_le_sum
  intro l _
  simp [weightPair,bandPrimes,mul_comm]

end
end Liouville.Residues
