import Liouville.ForecastPast
namespace Liouville.Residues
open Filter Topology Finset Classical
noncomputable section
variable {X : ℕ → ℕ}

/-- The site marginals can change under sampling by translated origins.
Only their sum needs an upper bound against bounded tests. -/
structure MarginData {k : ℕ} (w : Fin k → Bit) (X : ℕ → ℕ) (T : ℕ → TileSample k) (η budget : ℝ) where
  base : ℕ → ℕ
  stable : StableWindows base
  sub : ℕ → ℕ
  grows : Tendsto sub atTop atTop
  window : ∀ n, X n = base (sub n)
  d : Honest base
  maximal : Honest.value stable d = Honest.best stable
  ε : ℝ
  pos : 0 < ε
  small : η < Honest.allowance stable maximal pos
  half : η < 1/2
  predictor : RemoteBias stable
  continuity : ContinuousAt predictor.F η
  site : ∀ n, Fin (T n).size → Fin k → ℕ
  bias : ∀ n r i, ((T n).row r).a i =
    if decide (w i = 0) then predictor.A (sub n) (site n r i) else 1 - predictor.A (sub n) (site n r i)
  label : ∀ n r i, ((T n).row r).d i = orient (decide (w i = 0)) (d.tape (sub n) (site n r i))
  slack : ℝ
  cost : k * ε + slack ≤ budget
  slack_pos : 0 < slack

theorem MarginData.bound {k : ℕ} {T : ℕ → TileSample k} {η budget : ℝ}
    {w : Fin k → Bit} (M : MarginData w X T η budget) (he : 0 < η)
    (progression : ∀ᶠ n in atTop, Nonempty (ProgressionLaw (X n) (T n).wt (M.site n) M.slack)) :
    ∀ᶠ n in atTop, (T n).margin η ≤ budget := by
  have hl := calibrated_leakage M.stable M.maximal M.pos he M.small M.predictor.A
    (M.predictor.past M.half M.continuity) (M.predictor.calibration η)
  filter_upwards [progression,M.grows.eventually hl] with n hn h
  let f := fun j => omitted (predictions M.predictor.A η (M.sub n) j) (M.d.tape (M.sub n) j)
  have hb (j) : f j ∈ Set.Icc (0:ℝ) 1 := by
    unfold f omitted
    split <;> norm_num
  have hm := hn.some.bound f hb
  rw [M.window] at hm
  have heq : (T n).margin η = ∑ r, (T n).wt r * (∑ i, f (M.site n r i)) := by
    unfold TileSample.margin TileSample.avg TileRow.margin
    apply sum_congr rfl
    intro r _
    congr 1
    apply sum_congr rfl
    intro i _
    rw [M.bias,M.label]
    exact oriented_loss _ _ _ _ M.half
  rw [heq]
  exact hm.trans ((add_le_add_right
    (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) k)) _).trans M.cost)

end
end Liouville.Residues
