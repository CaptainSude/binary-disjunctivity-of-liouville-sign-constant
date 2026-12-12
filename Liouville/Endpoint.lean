import Liouville.StepMixture
import Liouville.Cells
import Liouville.TileAssembly
import Liouville.Moments

namespace Liouville
open Filter Topology
noncomputable section

variable {k : ℕ}

/-- A single frozen scale along a subsequence. η controls ambiguity of
the remote label, τ marks tile biases, and ε is the band tolerance. -/
structure WindowCore (w : Fin k → Bit) where
  X : ℕ → ℕ
  grows : Tendsto X atTop atTop
  rate : ℝ
  freq : Tendsto (fun n => frequency w (X n)) atTop (𝓝 rate)
  τ : ℝ
  η : ℝ
  ε : ℝ
  ht : 0 < τ
  he : 0 < η
  hp : 0 < ε
  leakage : ℝ
  W : ℕ
  remote : Residues.Cyclic.RemoteSource k X W η leakage
  dense : ∀ᶠ M in atTop, Residues.Cyclic.IntervalUniform k M W ((ε/48) / (20*k:ℝ)^2)
  scale : Residues.Cyclic.TileScale k W (ε/2)
  family : Residues.Cyclic.Family scale

def WindowCore.frozen {w : Fin k → Bit} (A : WindowCore w) :=
  A.family.freeze w (Residues.selected w (A.ε/2)) A.remote

def WindowCore.density {w : Fin k → Bit} (A : WindowCore w) (n : ℕ) :=
  Residues.meanOn (A.X n) (A.frozen.retained A.τ n)

structure WindowModel (w : Fin k → Bit) extends WindowCore w where
  H : Type
  E : Type
  [nH : NormedAddCommGroup H]
  [iH : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  counts : CountModel H E
  data : PredictionData counts
  link : Tendsto (fun n => Residues.meanOn (X n) ((family.freeze w (Residues.selected w (ε/2)) remote).retained τ n)) atTop (𝓝 data.coverage)
  accuracy : (ε + ε) / τ^k + k * data.error + leakage + 2*k*τ/η < 2

attribute [local instance] WindowModel.nH WindowModel.iH WindowModel.complete WindowModel.nE WindowModel.iE
theorem WindowCore.estimate (pnt : Residues.Cyclic.PrimeAsymptotics)
    (hk : 0 < k) {w : Fin k → Bit} (A : WindowCore w) :
    ∀ᶠ n in atTop, 2 ≤ (frequency w (A.X n) + frequency (opposite w) (A.X n) + A.ε + A.ε) /
      A.τ^k + (A.frozen.sample n).kept A.τ + A.leakage +
      (2*k*A.τ + (A.frozen.sample n).drift A.τ)/A.η := by
  have hg := Residues.selected_good pnt.dyadic hk w (half_pos A.hp)
  let F := A.family.freeze w (Residues.selected w (A.ε/2)) A.remote
  have tiles := A.family.projections A.grows hg A.remote
  have htile := F.data A.grows hg tiles
  have hshift := Residues.Cyclic.good_shift hg (show 0 < A.ε/4 by linarith [A.hp])
  have hpos := hg.grows.eventually (Residues.Cyclic.initial_transfer (η := A.ε/4) pnt F.hw
    (show 0 < A.ε/48 by linarith [A.hp]) hk w (by
      filter_upwards [A.dense,eventually_ge_atTop 1] with L hu hl
      exact Residues.Cyclic.to_initial hk hl (by linarith [A.hp]) hu))
  have hlarge := (hg.grows.comp A.grows).eventually (eventually_ge_atTop A.W)
  have hX := A.grows.eventually (eventually_ge_atTop 2)
  have htr := Residues.Cyclic.rough_transfer F.margins hg F.hw A.hp (by
    filter_upwards [htile,hX,hlarge,A.grows.eventually (A.scale.tail hg (half_pos A.hp)),
      (hg.grows.comp A.grows).eventually (eventually_ge_atTop (2*A.W*A.W))] with n ht hx hm ht' hl
    exact (ht.some.control F.hw hl ht').compare hx F.hw hm hk (half_pos A.hp)
      (F.margins.predictor.unit _))
  have hsl := Residues.Cyclic.good_shift hg
    (show 0 < F.margins.slack/((k*k:ℕ):ℝ) by have := F.margins.slack_pos; positivity)
  have hmargin := F.margins.bound A.he (by
    filter_upwards [htile,hX,hlarge,A.grows.eventually hsl] with n ht hx hm hs
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < ((k*k:ℕ):ℝ))] at hs
    exact ht.some.law.progression hx F.hw hm hs)
  obtain ⟨_,_,_,_,hsel⟩ := hg
  filter_upwards [A.grows.eventually hsel,A.grows.eventually hshift,
    A.grows.eventually hpos,hX,hmargin,
    htr] with n hn hsh hp hx hm hr
  have hcmp := hp hn.2.2.1 (A.X n) hx hsh
  have hs : (F.sample n).test ≤ frequency w (A.X n) +
      frequency (opposite w) (A.X n) + A.ε + A.ε := by
    linarith [hn.2.2.2]
  exact ((F.sample n).estimate A.ht A.he).trans
    (add_le_add_right (add_le_add (add_le_add_right
      (div_le_div_of_nonneg_right hs (pow_nonneg A.ht.le k)) _) hm) _)

theorem WindowCore.lower (odd : OddInput) (pnt : Residues.Cyclic.PrimeAsymptotics)
    (hk : 0 < k) {w : Fin k → Bit} (A : WindowCore w) {r : ℝ}
    (hr : (A.rate + A.rate + A.ε + A.ε) / A.τ^k + A.leakage + 2*k*A.τ/A.η < r) :
    ∀ᶠ n in atTop, 2-r < k*A.density n := by
  have hd := (complementary odd w).comp A.grows
  have ho : Tendsto (fun n => frequency (opposite w) (A.X n)) atTop (𝓝 A.rate) := by
    simpa [Function.comp_def] using A.freq.sub hd
  have ht := ((A.freq.add ho).add_const A.ε).add_const A.ε
  have hg := Residues.selected_good pnt.dyadic hk w (half_pos A.hp)
  let F := A.frozen
  have tiles := A.family.projections A.grows hg A.remote
  have hkept : Tendsto (fun n => (F.sample n).kept A.τ - k*A.density n) atTop (𝓝 0) := by
    simp only [F.kept_eq]
    exact Residues.Cyclic.sampled_limit A.grows hg hk F.hw (F.law A.grows hg)
      (F.retained A.τ) (fun _ _ => Residues.Cyclic.kept_unit _ _ _)
  have hdrift := F.drift_limit A.grows hg hk A.τ tiles
  have hlim := ((((ht.div_const (A.τ^k)).add hkept).add_const A.leakage).add
    ((hdrift.const_add (2*k*A.τ)).div_const A.η))
  filter_upwards [A.estimate pnt hk,(tendsto_order.mp hlim).2 r (by simpa using hr)] with n hn he
  unfold F at he
  linarith

theorem WindowModel.comparison (odd : OddInput) (pnt : Residues.Cyclic.PrimeAsymptotics)
    (hk : 0 < k) {w : Fin k → Bit} (A : WindowModel w) :
    2 ≤ (A.rate + A.rate + A.ε + A.ε) / A.τ^k + k * A.data.coverage +
      A.leakage + (2*k*A.τ + 0)/A.η := by
  have hd := (complementary odd w).comp A.grows
  have ho : Tendsto (fun n => frequency (opposite w) (A.X n)) atTop (𝓝 A.rate) := by
    simpa [Function.comp_def] using A.freq.sub hd
  have ht := ((A.freq.add ho).add_const A.ε).add_const A.ε
  have hg := Residues.selected_good pnt.dyadic hk w (half_pos A.hp)
  let F := A.toWindowCore.frozen
  have tiles := A.family.projections A.grows hg A.remote
  have hkept := F.kept_limit A.grows hg hk A.τ A.link
  have hdrift := F.drift_limit A.grows hg hk A.τ tiles
  exact ge_of_tendsto ((((ht.div_const (A.τ^k)).add hkept).add_const A.leakage).add
    ((hdrift.const_add (2*k*A.τ)).div_const A.η)) (A.toWindowCore.estimate pnt hk)

theorem WindowModel.rate_pos (odd : OddInput) (pnt : Residues.Cyclic.PrimeAsymptotics)
    (hk : 0 < k) {w : Fin k → Bit} (A : WindowModel w) : 0 < A.rate := by
  by_contra! h
  have hc := A.data.coverage_le_error
  have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) k)
  have hd := div_le_div_of_nonneg_right
    (show A.rate + A.rate + A.ε + A.ε ≤ A.ε + A.ε by linarith) (pow_nonneg A.ht.le k)
  have hl := A.comparison odd pnt hk
  rw [add_zero] at hl
  linarith [A.accuracy]

theorem WindowModel.recurrence (odd : OddInput) (pnt : Residues.Cyclic.PrimeAsymptotics)
    (hk : 0 < k) {w : Fin k → Bit} (A : WindowModel w) (N : ℕ) :
    ∃ n ≥ N, occurs w n := by
  by_contra! h
  have he : (fun n => frequency w (A.X n)) =ᶠ[atTop] fun _ => (0:ℝ) := by
    filter_upwards [A.grows.eventually (eventually_ge_atTop N)] with n hn
    exact zero_of_absent w h hn
  exact (A.rate_pos odd pnt hk).ne' (tendsto_nhds_unique A.freq (tendsto_const_nhds.congr' he.symm))

/-- Conditional endpoint. No instance of the input is claimed. -/
theorem disjunctive_of_models (odd : OddInput) (pnt : Residues.Cyclic.PrimeAsymptotics)
    (models : ∀ k ≥ 4, ∀ w : Fin k → Bit, Nonempty (WindowModel w)) :
    Disjunctive number := by
  intro k w N
  let w' : Fin (k+4) → Bit := fun i => if h : i.val < k then w ⟨i.val,h⟩ else 0
  obtain ⟨A⟩ := models (k+4) (by omega) w'
  obtain ⟨n,hn,h⟩ := A.recurrence odd pnt (by omega) N
  refine ⟨n,hn,fun i => ?_⟩
  rw [digits_number]
  simpa [w',i.isLt] using h ⟨i.val,by omega⟩

end
end Liouville
