import Liouville.FitError
namespace Liouville.Fit
open Residues Generated OrbitPredictor
noncomputable section

theorem thresholds {m q : ℕ} (hq : m < q) (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ y z : ℝ, y ≤ A → z ≤ δ →
      R^m * (((3:ℝ)^m+2)/R^q * y + (2/R)*z) ≤ ε := by
  let C := (3:ℝ)^m+2
  have hc : 0 < C := by unfold C; positivity
  let R := max 1 (C*|A|/(ε/2))
  have hr : 1 ≤ R := le_max_left _ _
  have hp := zero_lt_one.trans_le hr
  have ht : C * |A| ≤ R*(ε/2) := (div_le_iff₀ (half_pos he)).mp (le_max_right _ _)
  refine ⟨R,ε/2/(R^m*(2/R)),hp,by positivity,fun y z hy hz => ?_⟩
  have hb := (le_div_iff₀' (by positivity : 0 < R^m*(2/R))).mp hz
  have ha : R^m * (C/R^q * y) ≤ ε/2 := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ R^m * (R*(ε/2)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hy.trans (le_abs_self A)) hc.le).trans ht) (by positivity)
      _ = ε/2 * R^(m+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hq) (half_pos he).le
  rw [mul_add,← mul_assoc (R^m) (2/R)]
  exact (add_le_add ha hb).trans_eq (add_halves _)

theorem transfer {m q : ℕ} (hm : 2 ≤ m) (hq : m < q) (A : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ x : ℕ, 0 < mass x (x^2) → ∀ T : Set Row, (∀ g ∈ T, ∀ t, |g t| ≤ 1) →
    ∀ f : Row, power x q f ≤ A → (∀ h, Reach T η N h → score x f h ≤ δ) →
    ∃ b : Row, (∀ t, |b t| ≤ R*2) ∧ power x m (f-b) ≤ ε ∧
      ∀ g ∈ T, score x b g < R*η := by
  obtain ⟨R,δ,hr,hd,th⟩ := thresholds hq A he
  refine ⟨R,δ,hr,hd,fun η hη => ?_⟩
  obtain ⟨N,hn⟩ := exists_nat_gt (1/η^2)
  refine ⟨N,fun x hx T ht f hf htest => ?_⟩
  obtain ⟨h,r,hl,hg⟩ := fit hx (a := truncRow R f) (fun t => clip_bound _) ht hη
    ((div_lt_iff₀ (by positivity)).mp hn)
  refine ⟨rest R f h,rest_bound hr r.bound f,
    (rest_error hx hm hq.le hr r.bound hl).trans (th _ _ hf (htest h r)),fun g hmem => ?_⟩
  unfold score rest
  simp only [mul_assoc,mean_mul,abs_mul,abs_of_pos hr]
  exact mul_lt_mul_of_pos_left (hg g hmem) hr

end
end Liouville.Fit
