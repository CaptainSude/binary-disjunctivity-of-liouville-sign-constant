import Liouville.CommonMoment
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section
variable {a : ℝ} {x : ℕ}

def ordinaryOff (a : ℝ) (x : ℕ) (g : ℕ → ℝ) :=
  ∑ i : Band a x, ∑ l ∈ univ.erase i, meanOn x (twoLift a x g i l)

theorem unscale {p : ℕ} (hp : 0 < p) {u v e : ℝ} (h : |p*u-v| ≤ e) :
    |u - 1/(p:ℝ)*v| ≤ 1/(p:ℝ)*e := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hw : 0 ≤ 1/(p:ℝ) := by positivity
  have ht := mul_le_mul_of_nonneg_left h hw
  rwa [← abs_of_nonneg hw,← abs_mul,mul_sub,← mul_assoc,one_div_mul_cancel hp'.ne',
    one_mul,abs_of_nonneg hw] at ht

theorem ordinary_off_bound (a : ℝ) (hx : 2 ≤ x) {g : ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) :
    |ordinaryOff a x g - offRow a x g| ≤ (bandMass a x)^2 * (4*((radius a x)^8/mass x (x^2))) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have hp (i : Band a x) : 0 < i.val := (logBand_mem.mp i.property).1.pos
  apply le_trans _ (mul_le_mul_of_nonneg_right (pair_weights a x) (by positivity :
    0 ≤ 4*((radius a x)^8/mass x (x^2))))
  unfold ordinaryOff offRow
  rw [← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro l hl
  have he : twoLift a x g i l = liftDiv (i.val*l.val) (twoRow a x g i l) :=
    funext fun t => lift_product (p := bandPrimes (radius a x)) hp
      (band_coprime _ i l (mem_erase.mp hl).1.symm) g t
  rw [he]
  apply unscale (Nat.mul_pos (hp i) (hp l))
  apply (lift_pair hx (hp i) (hp l) (two_unit hg i l)).trans
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hm.le
  linarith [(logBand_mem.mp i.property).2.2,(logBand_mem.mp l.property).2.2]

theorem raw_cross (a : ℝ) (hx : 2 ≤ x) {g h : ℕ → ℝ}
    (hg : ∀ t, |g t| ≤ 1) (hh : ∀ t, |h t| ≤ 1) :
    |meanOn x (fun t => downSum (bandPrimes (radius a x)) g t * h t) -
      weightedRow a x (crossRow a x g h)| ≤
      bandMass a x * (2*((radius a x)^8/mass x (x^2))) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  unfold downSum weightedRow bandMass reciprocal
  simp_rw [sum_mul,mean_finset]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have hp := (logBand_mem.mp i.property).1.pos
  have he : (fun t => liftDiv (bandPrimes (radius a x) i) g t * h t) =
      liftDiv i.val (crossRow a x g h i) := by
    funext t
    unfold liftDiv bandPrimes crossRow
    split
    · rename_i hd
      rw [Nat.mul_div_cancel' hd]
    · simp
  rw [he]
  apply unscale hp
  rw [← mul_div_assoc]
  refine (lift_error hx hp ?_).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (logBand_mem.mp i.property).2.2 (by norm_num)) hm.le)
  intro t
  unfold crossRow
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hh _)).trans (hg _)

end
end Liouville.Residues
