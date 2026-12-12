import Liouville.Forecast
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

namespace HistoryLaw
variable {X : ℕ → ℕ} {k g : ℕ} (L : HistoryLaw X (k+g+1))

def fiber (w : Signs k) := univ.filter (fun z => projectPast k g z = w)

def weight (w : Signs k) := ∑ z ∈ fiber (g := g) w, L.p z
def hits (w : Signs k) := ∑ z ∈ fiber (g := g) w, L.p z * currentPlus z

def bias (w : Signs k) := L.hits w / L.weight w

theorem hits_bound (w : Signs k) : L.hits w ∈ Set.Icc (0:ℝ) (L.weight w) := by
  constructor
  · apply sum_nonneg
    intro z _
    exact mul_nonneg (L.nn _) (by unfold currentPlus; split <;> norm_num)
  · apply sum_le_sum
    intro z _
    exact mul_le_of_le_one_right (L.nn _) (by unfold currentPlus; split <;> norm_num)

theorem bias_unit (w : Signs k) : L.bias w ∈ Set.Icc (0:ℝ) 1 := by
  have hh := L.hits_bound w
  have hp := hh.1.trans hh.2
  unfold bias
  rcases hp.eq_or_lt with hz|hz
  · simp [← hz]
  exact ⟨div_nonneg hh.1 hz.le,(div_le_iff₀ hz).mpr (by rw [one_mul]; exact hh.2)⟩

theorem balance (w : Signs k) : L.weight w * L.bias w = L.hits w := by
  have hh := L.hits_bound w
  unfold bias
  by_cases h : L.weight w = 0
  · rw [h,zero_mul]
    exact le_antisymm hh.1 (hh.2.trans h.le)
  exact mul_div_cancel₀ _ h

theorem orthogonal (f : Signs k → ℝ) :
    ∑ z, L.p z * ((currentPlus z - L.bias (projectPast k g z)) * f (projectPast k g z)) = 0 := by
  rw [← sum_fiberwise univ (projectPast k g)]
  apply sum_eq_zero
  intro w _
  calc
    _ = ∑ z ∈ fiber (g := g) w, L.p z * ((currentPlus z - L.bias w) * f w) := by
      apply sum_congr rfl
      intro z hz
      rw [(mem_filter.mp hz).2]
    _ = (L.hits w - L.weight w * L.bias w) * f w := by
      unfold hits weight
      simp only [sum_mul,sub_mul,sum_sub_distrib,mul_sub,mul_assoc]
    _ = 0 := by rw [L.balance,sub_self,zero_mul]

def predictor : Predictor g := ⟨k,L.bias⟩

theorem minimize (f : Signs k → ℝ) :
    ∑ z, L.p z * (currentPlus z - L.bias (projectPast k g z))^2 ≤
    ∑ z, L.p z * (currentPlus z - f (projectPast k g z))^2 := by
  have h := L.orthogonal (fun w => 2*(L.bias w - f w))
  refine le_trans (le_of_eq (add_zero _).symm) ?_
  rw [← h,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (L.nn z)
  nlinarith [sq_nonneg (L.bias (projectPast k g z) - f (projectPast k g z))]

theorem mse_tends (S : StableWindows X) (f : Signs k → ℝ) :
    Tendsto (fun n => mse (X n) (f ∘ earlier 0 k g)) atTop
      (𝓝 (∑ z, L.p z * (currentPlus z - f (projectPast k g z))^2)) := by
  let F := fun z => (currentPlus z - f (projectPast k g z))^2
  apply (tendsto_finset_sum univ (fun z _ => (L.conv z).mul_const (F z))).congr'
  filter_upwards [S.positive] with n hn
  unfold mse meanOn
  rw [eq_div_iff hn.ne',mul_comm,← group_words _ _ _ hn F]
  unfold weightedSum
  apply sum_congr rfl
  intro j _
  dsimp only [F,Function.comp_apply]
  rw [current_eq _ (by omega),project_eq]

theorem uniform (S : StableWindows X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : Signs k → ℝ, (∀ w, |f w| ≤ 1) →
      |meanOn (X n) (fun j => (plus j - L.predictor.run j) * f (earlier 0 k g j))| < ε := by
  let W := history 1 (k+g+1)
  have ht : Tendsto (fun n => ∑ z, |law (X n) ((X n)^2) W z - L.p z|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,sum_const_zero] using
      tendsto_finset_sum univ (fun z _ => ((L.conv z).sub_const (L.p z)).abs)
  filter_upwards [S.positive,(tendsto_order.mp ht).2 _ he] with n hn h
  intro f hf
  let F := fun z => (currentPlus z - L.bias (projectPast k g z)) * f (projectPast k g z)
  have eq : meanOn (X n) (fun j => (plus j - L.predictor.run j) * f (earlier 0 k g j)) =
      ∑ z, law (X n) ((X n)^2) W z * F z := by
    unfold meanOn
    rw [div_eq_iff hn.ne',mul_comm (∑ z, _),← group_words _ _ W hn F]
    unfold weightedSum
    apply sum_congr rfl
    intro j _
    dsimp only [W,F,predictor,Predictor.run]
    rw [current_eq _ (by omega),project_eq]
  rw [eq]
  have hz : ∑ z, L.p z * F z = 0 := L.orthogonal f
  rw [← sub_zero (∑ z, law _ _ _ z * F z),← hz,← sum_sub_distrib]
  refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) h
  intro z _
  rw [← sub_mul,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  unfold F
  rw [abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) (hf _)
  have hb := L.bias_unit (projectPast k g z)
  unfold currentPlus
  split <;> apply abs_le.mpr <;> constructor <;> linarith [hb.1,hb.2]

end HistoryLaw

def Calibrated {g : ℕ} (X : ℕ → ℕ) (P : Predictor g) (ε : ℝ) (n : ℕ) :=
  ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) →
    |meanOn (X n) (fun j => (plus j - P.run j)*f (P.run j))| < ε

theorem HistoryLaw.calibrated {X : ℕ → ℕ} {k g : ℕ} (L : HistoryLaw X (k+g+1))
    (S : StableWindows X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Calibrated X L.predictor ε n := by
  filter_upwards [L.uniform S he] with n hn
  exact fun f hf => hn (f ∘ L.bias) (fun _ => hf _)

end
end Liouville.Residues
