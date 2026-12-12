import Liouville.Iteration

namespace Liouville
open Filter Topology
noncomputable section

def tolerance (a : ℕ) := (1/((a:ℝ)+1))^3

theorem tolerance_pos (a : ℕ) : 0 < tolerance a := by unfold tolerance; positivity

def initialLoss (a : ℕ) := 1/((a:ℝ)+1)
def stepCost (a : ℕ) := 3 * tolerance a

theorem accumulated : Tendsto (fun a : ℕ => ((2*(a+1):ℕ):ℝ)*stepCost a) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul 6
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  apply h.congr'
  filter_upwards with a
  unfold stepCost tolerance
  push_cast
  field_simp
  ring

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Both quadratic errors fall below the prescribed tolerance squared for
all sufficiently large windows at each fixed return scale. -/
theorem single_dilation {C : CountModel H E} {D : Set H}
    {G : Residues.Generators C D} {v : H} {c : ℕ → H}
    (R : G.Comparisons v c) (near : ∀ a, ‖v - c a‖ < tolerance a) (a : ℕ) :
    ∀ᶠ n in atTop,
      G.distanceAt (c a) (R.seq n) n < tolerance a ^ 2 ∧
      G.mismatch (c a) (R.seq n) n < tolerance a ^ 2 := by
  have h : ‖v - c a‖ ^ 2 < tolerance a ^ 2 :=
    pow_lt_pow_left₀ (near a) (norm_nonneg _) (by decide)
  exact ((R.near a).eventually (gt_mem_nhds h)).and
    ((R.dilated a).eventually (gt_mem_nhds h))

theorem accumulated_uniformity :
    Tendsto (fun a : ℕ => ((2*(a+1):ℕ):ℝ)*tolerance a) atTop (𝓝 0) := by
  have h := accumulated.div_const 3
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with a
  unfold stepCost
  ring

attribute [local instance] Residues.Family.fi Residues.Family.di

/-- Finite subgrid data for each sufficiently large harmonic window.
The terminal constant can depend on the accuracy but not on the scale. -/
structure ReturnData {C : CountModel H E} {D : Set H}
    {G : Residues.Generators C D} {v : H} {c : ℕ → H} (R : G.Comparisons v c) where
  uniformity : ℕ → ℝ
  cancel : Tendsto uniformity atTop (𝓝 0)
  grids : ∀ b : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ∀ᶠ n in atTop,
    Nonempty (Residues.Grid (G.F.moduli n) (G.X n) (G.Y n) (2*(a+1))
      (G.v (R.seq n) n) (G.v (c a) n) (G.v (c b) n) (G.corr v) (uniformity a)
      (initialLoss a) (tolerance a) (tolerance b) K)

omit [CompleteSpace H] in
theorem ReturnData.nonpos {C : CountModel H E} {D : Set H}
    {G : Residues.Generators C D} {v : H} {c : ℕ → H} {R : G.Comparisons v c}
    (A : ReturnData R) (near : ∀ a, ‖v - c a‖ < tolerance a) : G.corr v ≤ 0 := by
  by_contra! h
  have ht0 : Tendsto tolerance atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0)] using
      tendsto_one_div_add_atTop_nhds_zero_nat.pow 3
  obtain ⟨b,hb⟩ := (ht0.eventually (gt_mem_nhds (by positivity : 0 < G.corr v / 4))).exists
  change tolerance b < G.corr v / 4 at hb
  obtain ⟨K,hK,hgrid⟩ := A.grids b
  have hl : Tendsto initialLoss atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ((tendsto_const_nhds (x := 2*tolerance b) |>.add
    (((A.cancel.add hl).add accumulated_uniformity).const_mul K)).add hl).add accumulated
  have hz := G.F.total.eventually (lt_mem_nhds (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  have he : G.corr v ≤ _ := ge_of_tendsto ht (by
    apply Eventually.of_forall
    intro a
    obtain ⟨n,⟨grid⟩,⟨hn,hd⟩,⟨hf,_⟩,hp⟩ :=
      ((hgrid a).and ((single_dilation R near a).and ((single_dilation R near b).and hz))).exists
    exact grid.estimate (G.F.pos n) (G.positive n) hp (tolerance_pos a) hK (tolerance_pos b) hf hn hd)
  linarith

/-- A target for constructing the limiting harmonic model. These are hypotheses,
not claims that the paper's analytic constructions have been checked in Lean. -/
structure PredictionData (C : CountModel H E) where
  D : Set H
  closed : IsClosed D
  convex : Convex ℝ D
  clip : H → H
  cut : ℕ → E → E
  inside : ∀ y, clip y ∈ D
  comm : ∀ j y, C.J j (clip y) = cut j (C.J j y)
  nearest : ∀ j x, x ∈ D → ∀ z, ‖z - cut j z‖ ≤ ‖C.R j x - z‖
  generators : Residues.Generators C D
  coverage : ℝ
  error : ℝ
  seed : H
  member : seed ∈ D
  windows : ∀ j, ∀ ε : ℝ, 0 < ε →
    Nonempty (Residues.SeedWindow j coverage error (C.L j seed) ε)
  tile : ℕ → Set H
  subset : ∀ i, tile i ⊆ generators.G
  approx : ∀ i, D ∩ C.W i ⊆ closure (tile i)
  tests : ∀ v ∈ D, C.U v = v → (∀ i, v ∈ C.W i) →
    ∀ c : ℕ → H, (∀ a, c a ∈ tile (4*(a+1)+2)) → (∀ a, ‖v - c a‖ < tolerance a) →
    ∀ R : generators.Comparisons v c, ReturnData R

theorem PredictionData.coverage_le_error {C : CountModel H E} (A : PredictionData C) :
    A.coverage ≤ A.error := by
  have hs : ∀ j, A.coverage - A.error ≤ C.L j A.seed := by
    intro j
    exact Residues.SeedWindow.recover (A.windows j)
  obtain ⟨v,hv,hfix,hw,hcor⟩ := C.prediction A.D A.closed A.convex
    (C.stable A.D A.clip A.cut A.inside A.comm A.nearest)
    ⟨A.seed,A.member,hs⟩
  have ha (a : ℕ) : ∃ y ∈ A.tile (4*(a+1)+2), ‖v - y‖ < tolerance a := by
    simpa only [dist_eq_norm] using Metric.mem_closure_iff.mp
      (A.approx (4*(a+1)+2) ⟨hv,hw _⟩) _ (tolerance_pos a)
  choose c hc hnear using ha
  obtain ⟨R⟩ := A.generators.realize hv hfix c (fun a => A.subset _ (hc a))
  have hl := (R.toRealizes.rep A.generators).lower hcor
  exact sub_nonpos.mp (hl.trans ((A.tests v hv hfix hw c hc hnear R).nonpos hnear))

end
end Liouville
