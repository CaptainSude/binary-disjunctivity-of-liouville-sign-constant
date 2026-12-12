import Liouville.ReturnScale
namespace Liouville
open Filter Topology Residues Fit OrbitPredictor
noncomputable section

theorem pair_comm (X Y : ℕ) (v f : Row) : pair X Y v f = pair X Y f v := by
  simp only [pair,mul_comm]

theorem pair_near {X Y : ℕ} {v w : Row} {t : ℝ}
    (hm : 0 < mass X Y) (ht : 0 < t)
    (hn : weightedSum X Y (fun i => (v i-w i)^2) / mass X Y < t^2)
    {f : Row} (hf : ∀ i, |f i| ≤ 1) :
    |pair X Y v f - pair X Y w f| ≤ t := by
  rw [← pair_sub]
  have hp := pair_bound hm ht (v-w) f hf
  simp only [Pi.sub_apply] at hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*t)
  linarith

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : CountModel H E} {D : Set H} {G : Generators C D} {v : H} {c : ℕ → H}

theorem return_start (a : ℕ) (R : G.Comparisons v c) (hy : ∀ n, G.Y n = G.X n ^ 2)
    (near : ∀ j, ‖v-c j‖ < tolerance j) {δ : ℝ} (hd : 0 < δ) :
    ∃ j ≥ a, ∀ᶠ n in atTop, ∀ f : Row, (∀ t, |f t| ≤ 1) →
      score (G.X n) (sign-f) (G.v (c j) n) < δ/4 →
      G.corr v ≤ |pair (G.X n) (G.Y n) (G.v (R.seq n) n) (dilate 1 f)| + δ := by
  have ht : Tendsto tolerance atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0)] using tendsto_one_div_add_atTop_nhds_zero_nat.pow 3
  obtain ⟨j,hja,hj⟩ := ((eventually_ge_atTop a).and (ht.eventually (gt_mem_nhds (by positivity : 0 < δ/4)))).exists
  refine ⟨j,hja,?_⟩
  filter_upwards [single_dilation R near j,
    R.ordinary.eventually (lt_mem_nhds (show G.corr v - δ/4 < G.corr v by linarith))] with n hn ho
  intro f hf hs
  have h₁ := pair_near (G.positive n) (tolerance_pos j) hn.1 (fun i => (sign_abs i).le)
  have h₂ := pair_near (G.positive n) (tolerance_pos j) hn.1 hf
  change G.corr v - δ/4 < pair (G.X n) (G.Y n) sign (G.v (R.seq n) n) at ho
  change |pair (G.X n) (G.X n ^ 2) (sign-f) (G.v (c j) n)| < δ/4 at hs
  rw [← hy,pair_sub,pair_comm _ _ sign,pair_comm _ _ f] at hs
  rw [pair_comm] at ho
  rw [show dilate 1 f = f by funext i; simp [dilate]]
  linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_lt.mp hs).2,
    le_abs_self (pair (G.X n) (G.Y n) (G.v (R.seq n) n) f)]

end
end Liouville
