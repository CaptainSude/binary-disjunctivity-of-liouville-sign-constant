import Liouville.LogDivision
namespace Liouville.Interval
open Filter Fit Finset Residues
noncomputable section
variable {x W r : ℕ} {e : ℝ}

theorem unit_gap (hx : 2 ≤ x) (hw : 0 < W) (he : 0 ≤ e)
    (hsize : (W:ℝ) ≤ (x+1:ℝ)*e) (f : Row) (hf : ∀ t, |f t| ≤ 1) :
    |(layout hx W).gap f| ≤ 5*e := by
  let L := layout hx W
  have ha : 0 ≤ L.gap (fun t => 1-f t) :=
    sub_nonneg.mpr (L.dominated _ fun t => sub_nonneg.mpr (abs_le.mp (hf t)).2)
  have hb : 0 ≤ L.gap (fun t => 1+f t) :=
    sub_nonneg.mpr (L.dominated _ fun t => by linarith [(abs_le.mp (hf t)).1])
  rw [Layout.gap_sub] at ha
  rw [Layout.gap_add] at hb
  have hh : L.gap (fun _ => 1) ≤ 5*e := gap_one hx hw he hsize
  change |L.gap f| ≤ 5*e
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def sliceCorr (j : Index x W) (r : ℕ) (f g : Row) :=
  ratio j r * corr (subrow j r f) (shiftRow j r g)

theorem slice_eq (hx : 2 ≤ x) (hr : 0 < r) (j : Index x W) (f g : Row) :
    (r:ℝ)*(layout hx W).avg j (fun t => f t * liftDiv r g t) = sliceCorr j r f g := by
  change (r:ℝ) * ((∑ n ∈ tile j, f (n+1)*liftDiv r g (n+1))/((tile j).card:ℝ)) = _
  rw [stride_sum hr,tile,Nat.card_Ico,Nat.add_sub_cancel_left]
  unfold sliceCorr corr ratio
  by_cases h : size j r = 0
  · haveI : IsEmpty (Fin (size j r)) := by rw [h]; infer_instance
    simp [h]
  have hh : (size j r:ℝ) ≠ 0 := by exact_mod_cast h
  field_simp

theorem trace_gap (hx : 2 ≤ x) (hr : 0 < r) (hw : r ≤ W) (he : 0 < e)
    (hsize : 10*(W:ℝ)^2 ≤ (x+1:ℝ)*e) (hlog : 8*Real.log W ≤ mass x (x^2)*e)
    (f g : Row) (hf : ∀ t, |f t| ≤ 1) (hg : ∀ t, |g t| ≤ 1) :
    |pair x (x^2) g (dilate r f) -
      ∑ j : Index x W, (layout hx W).μ j * sliceCorr j r f g| ≤ e := by
  let h := fun t => f t * liftDiv r g t
  have hu (t) : |h t| ≤ 1 := by
    unfold h liftDiv
    split
    · rw [abs_mul]
      exact mul_le_one₀ (hf _) (abs_nonneg _) (hg _)
    simp
  have hp : 0 < W := hr.trans_le hw
  have hs : (W:ℝ) ≤ (x+1:ℝ)*(e/(10*W)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  have ha := unit_gap hx hp (by positivity) hs h hu
  have h₁ : (r:ℝ)* |(layout hx W).gap h| ≤ e/2 := by
    apply (mul_le_mul (Nat.cast_le.mpr hw) ha (abs_nonneg _) (by positivity)).trans
    field_simp
    linarith
  have h₂ := lift_log hx hr (f := fun t => g t * f (r*t)) (fun t => by
    rw [abs_mul]; exact mul_le_one₀ (hg _) (abs_nonneg _) (hf _))
  have h₃ : 4*Real.log r / mass x (x^2) ≤ e/2 := by
    rw [div_le_iff₀ (by linarith [harm_lower hx] : 0 < mass x (x^2))]
    linarith [Real.log_le_log (by positivity) (Nat.cast_le.mpr hw : (r:ℝ) ≤ W)]
  have eq : liftDiv r (fun t => g t * f (r*t)) = h := by
    funext t
    unfold h liftDiv
    split
    · next ht => dsimp only; rw [Nat.mul_div_cancel' ht,mul_comm]
    simp
  rw [eq] at h₂
  have heq : (r:ℝ)*(layout hx W).integral h =
      ∑ j : Index x W, (layout hx W).μ j * sliceCorr j r f g := by
    rw [Layout.integral,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm]
    exact congrArg _ (slice_eq hx hr j f g)
  rw [← heq]
  rw [Layout.gap,← abs_of_pos (by positivity : (0:ℝ)<r),← abs_mul,mul_sub] at h₁
  change |meanOn x (fun t => g t * f (r*t)) - _| ≤ e
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2])

end
end Liouville.Interval
