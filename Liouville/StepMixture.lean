import Liouville.Replacement
import Liouville.AppliedMargin

namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

/-- Splitting a band into a fixed finite list of arithmetic progressions
allows the proportions of the individual classes to depend on the window. -/
structure StepMixture (X : ℕ → ℕ) where
  count : ℕ
  band : Fin count → StepBand X
  wt : ℕ → Fin count → ℝ
  nn : ∀ n i, 0 ≤ wt n i
  total : ∀ n, ∑ i, wt n i = 1

variable {X : ℕ → ℕ} {k : ℕ}

def StepMixture.score (D : StepMixture X) (w : Fin k → Bit) (A : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ i, D.wt n i * pairAvg (D.band i) w A n

theorem StepMixture.replace {S : StableWindows X} (D : StepMixture X) (B : RemoteBias S)
    (w : Fin k → Bit) :
    Tendsto (fun n => D.score w (fun _ => plus) n - D.score w B.A n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h (i) := Metric.tendsto_nhds.mp (B.pair_replace (D.band i) w) (ε/2) (by positivity)
  filter_upwards [eventually_all.mpr h] with n hn
  rw [Real.dist_eq,sub_zero,score,score,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have heq : ∑ i, D.wt n i * (ε/2) = ε/2 := by rw [← sum_mul,D.total,one_mul]
  refine lt_of_le_of_lt (sum_le_sum ?_) (heq.trans_lt (by linarith))
  intro i _
  rw [← mul_sub,abs_mul,abs_of_nonneg (D.nn n i)]
  apply mul_le_mul_of_nonneg_left _ (D.nn n i)
  simpa only [Real.dist_eq,sub_zero] using (hn i).le

variable {T : ℕ → TileSample k} {η budget : ℝ} {w : Fin k → Bit}

theorem MarginData.transfer (M : MarginData w X T η budget)
    (D : StepMixture M.base) {ε : ℝ} (he : 0 < ε)
    (tile : ∀ᶠ n in atTop, (T n).test ≤ D.score w M.predictor.A (M.sub n) + ε/2) :
    ∀ᶠ n in atTop, (T n).test ≤ D.score w (fun _ => plus) (M.sub n) + ε := by
  have ht := (D.replace M.predictor w).comp M.grows
  filter_upwards [tile,(tendsto_order.mp ht).1 (-(ε/2)) (by linarith)] with n hn h
  dsimp only [Function.comp_apply] at h
  linarith

end
end Liouville.Residues
