import Liouville.VariablePrime
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

theorem prefix_pair {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (y : ℕ)
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |weightedSum 0 y f - weightedSum 0 (y/(p*q)) f| ≤ (p:ℝ)+q := by
  rw [← Nat.div_div_eq_div_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (prefix_tail hp y hf) (prefix_tail hq (y/p) hf))

theorem lift_pair {x p q : ℕ} (hx : 2 ≤ x) (hp : 0 < p) (hq : 0 < q)
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |((p*q:ℕ):ℝ)*meanOn x (liftDiv (p*q) f) - meanOn x f| ≤
      2*((p:ℝ)+q) / mass x (x^2) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have h : x ≤ x^2 := by nlinarith
  have hq' := Nat.mul_pos hp hq
  rw [meanOn,meanOn,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hm,
    prefix_split h,prefix_split h,mul_sub,prefix_div hq',prefix_div hq']
  apply div_le_div_of_nonneg_right _ hm.le
  obtain ⟨l,u⟩ := abs_le.mp (prefix_pair hp hq x hf)
  obtain ⟨l',u'⟩ := abs_le.mp (prefix_pair hp hq (x^2) hf)
  exact abs_le.mpr (by constructor <;> linarith)

variable {I : Type} [Fintype I] {p : I → ℕ} {i l : I}

omit [Fintype I] in
theorem lift_product (hp : ∀ i, 0 < p i) (hc : Nat.Coprime (p i) (p l)) (f : ℕ → ℝ) (n : ℕ) :
    liftDiv (p i) f n * liftDiv (p l) f n =
      liftDiv (p i*p l) (fun t => f (p i*t) * f (p l*t)) n := by
  unfold liftDiv
  by_cases hi : p i ∣ n
  · by_cases hl : p l ∣ n
    · have hd := hc.mul_dvd_of_dvd_of_dvd hi hl
      rw [if_pos hi,if_pos hl,if_pos hd]
      dsimp only
      obtain ⟨m,rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (Nat.mul_pos (hp i) (hp l)),mul_assoc,
        Nat.mul_div_cancel_left _ (hp i),mul_left_comm (p i) (p l),
        Nat.mul_div_cancel_left _ (hp l),mul_comm]
    · rw [if_neg hl,if_neg (fun h => hl (dvd_of_mul_left_dvd h)),mul_zero]
  · rw [if_neg hi,if_neg (fun h => hi (dvd_of_mul_right_dvd h)),zero_mul]

variable [DecidableEq I]

theorem insert_pair (hc : ∀ i l, i ≠ l → Nat.Coprime (p i) (p l)) (hil : i ≠ l)
    (j t : ℕ) (hi : ¬ p i ∣ t) (hl : ¬ p l ∣ t) :
    indicator p (j+2) (p i*p l*t) = indicator p j t := by
  rw [mul_assoc,indicator_insert hc i (j+1) _ (fun h => hi ((hc i l hil).dvd_of_dvd_mul_left h)),
    indicator_insert hc l j _ hl]

theorem pair_error {x : ℕ} (hx : 2 ≤ x) (hp : ∀ i, 0 < p i)
    (hc : ∀ i l, i ≠ l → Nat.Coprime (p i) (p l)) (hil : i ≠ l)
    (j : ℕ) {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) :
    |((p i*p l:ℕ):ℝ)*meanOn x (fun n => liftDiv (p i*p l) f n * indicator p (j+2) n) -
      meanOn x (fun t => f t * indicator p j t)| ≤
      2*((p i:ℝ)+p l)/mass x (x^2) +
        ((1/(p i:ℝ)+2/mass x (x^2)) + (1/(p l:ℝ)+2/mass x (x^2))) := by
  let g := fun t => f t * indicator p (j+2) (p i*p l*t)
  have hg (t : ℕ) : |g t| ≤ 1 := by
    unfold g
    rw [abs_mul,abs_of_nonneg (indicator_unit _ _ _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (indicator_unit _ _ _).2).trans (hf t)
  have he : (fun n => liftDiv (p i*p l) f n * indicator p (j+2) n) = liftDiv (p i*p l) g := by
    funext n
    unfold liftDiv g
    split
    · rename_i hd
      rw [Nat.mul_div_cancel' hd]
    · simp
  rw [he]
  apply (abs_sub_le _ (meanOn x g) _).trans
  apply add_le_add (lift_pair hx (hp i) (hp l) hg)
  rw [← mean_sub]
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  apply (mean_abs hm _).trans
  apply le_trans _ (add_le_add (multiple_fraction hx (hp i)) (multiple_fraction hx (hp l)))
  rw [← mean_add]
  apply mean_mono hm
  intro t _
  unfold g
  rw [← mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hf t)).trans
  have ha := indicator_unit p (j+2) (p i*p l*t)
  have hb := indicator_unit p j t
  split_ifs with h k k
  · exact abs_le.mpr (by constructor <;> linarith [ha.1,ha.2,hb.1,hb.2])
  · exact abs_le.mpr (by constructor <;> linarith [ha.1,ha.2,hb.1,hb.2])
  · exact abs_le.mpr (by constructor <;> linarith [ha.1,ha.2,hb.1,hb.2])
  · simp [insert_pair hc hil j t h k]

end
end Liouville.Residues
