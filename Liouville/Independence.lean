import Liouville.NetWindow
namespace Liouville.Residues
open Filter Topology
noncomputable section

theorem CodedWindow.abs_bound {j : ℕ} {c u : ℝ} (hu : 0 < u) (hs : u ≤ 1/2)
    (W : CodedWindow j c (2*(u^2))) : |c| ≤ 12*u := by
  have h₁ := W.estimate (t := u) (by rwa [abs_of_pos hu])
  have h₂ := W.estimate (t := -u) (by rwa [abs_neg,abs_of_pos hu])
  exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith) hu,
    le_of_mul_le_mul_left (by linarith) hu⟩

theorem uniform_independence (hm : MertensInput) {a : ℝ} (ha : 0 < a) (hu : 8*a < 1)
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, ∀ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) →
      NetAt (blockLen a x) g δ →
      |countMoment a j x g - independent a j x * meanOn x g| < ε := by
  let u := min (ε/24) (1/2)
  have hp : 0 < u := lt_min (by positivity) (by norm_num)
  refine ⟨u^2,by positivity,?_⟩
  filter_upwards [log_windows hm ha hu j (by positivity : 0 < u^2)] with x h
  intro g hg hn
  obtain ⟨W⟩ := h g hg hn
  have hb := W.abs_bound hp (min_le_right _ _)
  have eq : meanOn x (single (bandPrimes (radius a x)) j g) =
      countMoment a j x g - independent a j x * meanOn x g := by
    unfold countMoment
    rw [← mean_mul,← mean_sub]
    congr 1
    funext t
    unfold single independent
    ring
  rw [eq] at hb
  exact hb.trans_lt (by linarith [show u ≤ ε/24 from min_le_left _ _])

variable {a : ℝ} {X : ℕ → ℕ} {g : ℕ → ℕ → ℝ}

def ShortBlocks (a : ℝ) (X : ℕ → ℕ) (g : ℕ → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, NetAt (blockLen a (X n)) (g n) ε

theorem ShortBlocks.covariance (h : ShortBlocks a X g) (hm : MertensInput)
    (ha : 0 < a) (hu : 8*a < 1) (hx : Tendsto X atTop atTop)
    (hg : ∀ n t, |g n t| ≤ 1) (j : ℕ) :
    Tendsto (fun n => countMoment a j (X n) (g n) -
      independent a j (X n) * meanOn (X n) (g n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,ht⟩ := uniform_independence hm ha hu j he
  filter_upwards [hx.eventually ht,h δ hd] with n hn hnet
  rw [Real.dist_eq,sub_zero]
  exact hn _ (hg n) hnet

theorem ShortBlocks.condition (h : ShortBlocks a X g) (hm : MertensInput)
    (ha : 0 < a) (hu : 8*a < 1) (hx : Tendsto X atTop atTop)
    (hg : ∀ n t, |g n t| ≤ 1) (j : ℕ) {m : ℝ}
    (hl : Tendsto (fun n => meanOn (X n) (g n)) atTop (𝓝 m)) :
    Tendsto (fun n => conditional a j (X n) (g n)) atTop (𝓝 m) := by
  apply (conditional_iff hm ha hu hx).mpr
  have ht := ((independent_limit hm ha j).comp hx).mul hl
  simpa only [Function.comp_apply,zero_add,sub_add_cancel] using
    (h.covariance hm ha hu hx hg j).add ht

theorem ShortBlocks.difference (h : ShortBlocks a X g) (hm : MertensInput)
    (ha : 0 < a) (hu : 8*a < 1) (hx : Tendsto X atTop atTop)
    (hg : ∀ n t, |g n t| ≤ 1) (j : ℕ) :
    Tendsto (fun n => conditional a j (X n) (g n) - meanOn (X n) (g n)) atTop (𝓝 0) := by
  have ht := (fraction_limit hm ha hu j).comp hx
  have hb : IsBoundedUnder (· ≤ ·) atTop
      ((fun x : ℝ => ‖x‖) ∘ (fun n => meanOn (X n) (g n))) := by
    refine ⟨1,?_⟩
    change ∀ᶠ n in atTop, ‖meanOn (X n) (g n)‖ ≤ 1
    filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
    rw [Real.norm_eq_abs]
    exact observe_bound (a := a) hn (hg n) none
  have hd := ((frequency_error hu j).comp hx).zero_mul_isBoundedUnder_le hb
  have hv := ((h.covariance hm ha hu hx hg j).sub hd).div ht (poisson_pos j).ne'
  rw [sub_zero,zero_div] at hv
  apply hv.congr'
  filter_upwards [(tendsto_order.mp ht).1 0 (poisson_pos j)] with n hn
  simp only [Pi.div_apply,Function.comp_apply,conditional] at hn ⊢
  rw [div_sub' hn.ne']
  ring

end
end Liouville.Residues
