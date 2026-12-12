import Liouville.GapLoss
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

def squareGap (x : ℕ) (f g : ℕ → ℝ) := meanOn x (fun j => (f j - g j)^2)

theorem midpoint_gap (x : ℕ) {b : ℕ} (P Q : Predictor b) :
    squareGap x P.run Q.run =
      2*mse x P.run + 2*mse x Q.run - 4*mse x (P.mid Q).run := by
  unfold squareGap mse meanOn weightedSum
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div]
  congr 1
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [Predictor.mid_run]
  ring

variable {X : ℕ → ℕ} (S : StableWindows X)

theorem StableWindows.gap_bound {i r : ℕ} (hi : i ≤ r)
    (P : Predictor i) (Q : Predictor r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, squareGap (X n) P.run Q.run <
      2*Predictor.loss S P + 2*Predictor.loss S Q - 4*S.optimal i + ε := by
  let M := P.mid (Q.shift hi)
  have ht := (((Predictor.loss_limit S P).const_mul 2).add
    ((Predictor.loss_limit S Q).const_mul 2)).sub ((Predictor.loss_limit S M).const_mul 4)
  have hu := (tendsto_order.mp ht).2
    (2*Predictor.loss S P + 2*Predictor.loss S Q - 4*S.optimal i + ε)
    (by linarith [S.lower M])
  filter_upwards [hu] with n hn
  have h := midpoint_gap (X n) P (Q.shift hi)
  rw [Predictor.shift_run] at h
  rw [h]
  exact hn

structure RemoteBias where
  A : ℕ → ℕ → ℝ
  unit : ∀ n j, A n j ∈ Set.Icc (0:ℝ) 1
  optimal : Tendsto (fun n => mse (X n) (A n)) atTop (𝓝 S.remoteLoss)
  approximate : ∀ ε : ℝ, 0 < ε → ∀ g : ℕ, ∃ P : Predictor g,
    ∀ᶠ n in atTop, squareGap (X n) P.run (A n) < ε
  tests : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) →
    |meanOn (X n) (fun j => (plus j - A n j)*f (A n j))| < ε

theorem StableWindows.remote_bias : Nonempty (RemoteBias S) := by
  classical
  let e := fun i : ℕ => 1/((i:ℝ)+1)
  have ep (i) : 0 < e i := by unfold e; positivity
  have et : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hp hb hc using fun i => S.near_best i (ep i)
  let good (r n : ℕ) :=
    Calibrated X (P r) (e r) n ∧
    dist (mse (X n) (P r).run) (Predictor.loss S (P r)) < e r ∧
    ∀ i ∈ range (r+1), squareGap (X n) (P i).run (P r).run <
      2*Predictor.loss S (P i) + 2*Predictor.loss S (P r) - 4*S.optimal i + e r
  have he (r : ℕ) : ∀ᶠ n in atTop, good r n := by
    refine (hc r _ (ep r)).and ((Metric.tendsto_nhds.mp
      (Predictor.loss_limit S (P r)) _ (ep r)).and ?_)
    apply (eventually_all_finset _).mpr
    exact fun i hi => S.gap_bound (Nat.le_of_lt_succ (mem_range.mp hi)) _ _ (ep r)
  let d (n : ℕ) := Nat.findGreatest (fun r => good r n) n
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop r,he r] with n hn h
    exact Nat.le_findGreatest hn h
  have hg : ∀ᶠ n in atTop, good (d n) n := by
    filter_upwards [he 0] with n hn
    exact Nat.findGreatest_spec (P := fun r => good r n) (Nat.zero_le n) hn
  have hl : Tendsto (fun r => Predictor.loss S (P r)) atTop (𝓝 S.remoteLoss) := by
    have hu := S.optimal_tends.add et
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le S.optimal_tends hu
      (fun i => S.lower _) (fun i => (hp i).le)
  refine ⟨⟨fun n => (P (d n)).run, fun n => hb (d n), ?_, ?_, ?_⟩⟩
  · refine (hl.comp hd).congr_dist ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (et.comp hd) (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hg] with n hn
    rw [dist_comm]
    exact hn.2.1.le
  · intro ε hε g
    have hf := (hl.const_mul 2).sub (S.optimal_tends.const_mul 4)
    have hv := (hl.const_mul 2).add et
    obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop g).and
      ((tendsto_order.mp hf).2 (ε/2 - 2*S.remoteLoss) (by linarith))).exists
    refine ⟨(P i).shift hi,?_⟩
    filter_upwards [hg,hd.eventually (eventually_ge_atTop i),
      hd.eventually ((tendsto_order.mp hv).2 (ε/2 + 2*S.remoteLoss) (by linarith))]
      with n hn hn' hs
    rw [Predictor.shift_run]
    exact (hn.2.2 i (mem_range.mpr (Nat.lt_succ_of_le hn'))).trans (by linarith)
  · intro ε hε
    filter_upwards [hg,hd.eventually ((tendsto_order.mp et).2 _ hε)] with n hn hs
    exact fun f hf => (hn.1 f hf).trans hs

end
end Liouville.Residues
