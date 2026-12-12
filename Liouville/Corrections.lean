import Liouville.Compression

namespace Liouville.Residues
open Finset
noncomputable section
variable {X Y B : ℕ} {T : Type} [Fintype T]

theorem entropy_prior (h : 0 < mass X Y) (word : ℕ → T)
    (q : T → ℝ) (hp : ∀ t, 0 < q t) (hq : ∑ t, q t = 1) :
    mass X Y * entropy X Y word ≤ weightedSum X Y (fun n => -Real.log (q (word n))) := by
  rw [group_words X Y word h (fun t => -Real.log (q t))]
  apply mul_le_mul_of_nonneg_left _ h.le
  have aux (t : T) :
      law X Y word t * (-Real.log (law X Y word t)) ≤
      law X Y word t * (-Real.log (q t)) + (q t - law X Y word t) := by
    rcases (law_nonneg X Y word h t).eq_or_lt with hz|ht
    · simpa [← hz] using (hp t).le
    have hr := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hp t) ht)) ht.le
    rw [Real.log_div (hp t).ne' ht.ne',mul_sub,mul_sub,mul_div_cancel₀ _ ht.ne'] at hr
    linarith
  exact (sum_le_sum (s := univ) fun t _ => aux t).trans_eq (by
    rw [sum_add_distrib,sum_sub_distrib,hq,law_total X Y word h,sub_self,add_zero])

abbrev Label := Fin 3
abbrev Block (B : ℕ) := Fin B → Label

def mistakes (v w : Block B) : ℝ := ∑ i, if v i = w i then (0:ℝ) else 1

/-- Give each possible correction relative weight t. -/
def noise (t : ℝ) (a b : Label) := (if a = b then 1 else t) / (1 + 2*t)

theorem noise_pos {t : ℝ} (ht : 0 < t) (a b : Label) : 0 < noise t a b := by
  unfold noise
  split <;> positivity

theorem noise_total {t : ℝ} (ht : 0 < t) (a : Label) : ∑ b, noise t a b = 1 := by
  unfold noise
  rw [← sum_div, div_eq_iff (by positivity : 1+2*t ≠ 0)]
  simp_rw [show ∀ b : Label, (if a = b then (1:ℝ) else t) =
    (if a = b then 1-t else 0) + t by intro b; split <;> ring]
  simp [sum_add_distrib,Label]
  ring

def channel (t : ℝ) (v w : Block B) := ∏ i, noise t (v i) (w i)

theorem channel_pos {t : ℝ} (ht : 0 < t) (v w : Block B) : 0 < channel t v w :=
  prod_pos (fun _ _ => noise_pos ht _ _)

theorem channel_total {t : ℝ} (ht : 0 < t) (v : Block B) : ∑ w, channel t v w = 1 := by
  unfold channel
  rw [← Fintype.prod_sum (κ := fun _ : Fin B => Label) (fun i b => noise t (v i) b)]
  simp [noise_total ht]

theorem channel_cost {t : ℝ} (ht : 0 < t) (v w : Block B) :
    -Real.log (channel t v w) ≤ B * (2*t) + mistakes v w * (-Real.log t) := by
  unfold channel mistakes
  rw [Real.log_prod _ _ (fun _ _ => (noise_pos ht _ _).ne'),← sum_neg_distrib,sum_mul]
  have he : (B:ℝ) * (2*t) = ∑ _ : Fin B, 2*t := by simp
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1+2*t by positivity)
  unfold noise
  split
  · rw [Real.log_div one_ne_zero (by positivity), Real.log_one]
    linarith
  · rw [Real.log_div ht.ne' (by positivity)]
    linarith

/-- The encoder may depend on the entire sampled integer. No independence
between the selected approximation and the error positions is required. -/
theorem corrections (h : 0 < mass X Y) (word : ℕ → Block B)
    (prior : T → ℝ) (hp : ∀ a, 0 < prior a) (htot : ∑ a, prior a = 1)
    (encode : ℕ → T) (decode : T → Block B) {t : ℝ} (ht : 0 < t) :
    mass X Y * entropy X Y word ≤
      weightedSum X Y (fun n => -Real.log (prior (encode n))) +
      mass X Y * (B * (2*t)) +
      weightedSum X Y (fun n => mistakes (decode (encode n)) (word n)) * (-Real.log t) := by
  let q := fun w => ∑ a, prior a * channel t (decode a) w
  have hq (w : Block B) (a : T) : prior a * channel t (decode a) w ≤ q w :=
    single_le_sum (f := fun b => prior b * channel t (decode b) w)
      (fun b _ => mul_nonneg (hp b).le (channel_pos ht _ _).le) (mem_univ a)
  have hpos (w : Block B) : 0 < q w :=
    (mul_pos (hp _) (channel_pos ht _ _)).trans_le (hq w (encode 0))
  have htotal : ∑ w, q w = 1 := by
    unfold q
    rw [sum_comm]
    simp only [← mul_sum,channel_total ht,mul_one,htot]
  refine (entropy_prior h word q hpos htotal).trans ?_
  have step (n : ℕ) : -Real.log (q (word n)) ≤ -Real.log (prior (encode n)) +
      B * (2*t) + mistakes (decode (encode n)) (word n) * (-Real.log t) := by
    have hl := Real.log_le_log (mul_pos (hp _) (channel_pos ht _ _)) (hq (word n) (encode n))
    rw [Real.log_mul (hp _).ne' (channel_pos ht _ _).ne'] at hl
    linarith [channel_cost ht (decode (encode n)) (word n)]
  unfold weightedSum mass
  rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (step _) (by positivity)

end
end Liouville.Residues
