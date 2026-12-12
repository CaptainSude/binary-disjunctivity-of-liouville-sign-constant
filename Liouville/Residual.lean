import Liouville.Extraction
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

namespace Predictor
variable {g : ℕ}

def perturb (Q P : Predictor g) (t : ℝ) : Predictor g where
  k := Q.k+P.k
  read z := Q.read (suffix _ (by omega) z) + t * P.read (suffix _ (by omega) z)

theorem perturb_run (Q P : Predictor g) (t : ℝ) (j : ℕ) :
    (Q.perturb P t).run j = Q.run j + t * P.run j := by
  simp only [run,perturb,suffix_read]

end Predictor

private theorem quadratic {y a q f t : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hf : |f| ≤ 1) (ht : 0 < t) (hu : t ≤ 1) :
    (y-(q+t*f))^2 + 2*t*((y-a)*f) ≤ (y-a)^2 + 2*t^2 + 5*(q-a)^2/t^2 := by
  have htf : |t*f| ≤ 1 := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_one₀ hu (abs_nonneg _) hf
  have hb : |y-a-t*f| ≤ 2 := abs_le.mpr
    ⟨by linarith [hy.1,ha.2,(abs_le.mp htf).2],by linarith [hy.2,ha.1,(abs_le.mp htf).1]⟩
  have he : 2*|q-a| *2 ≤ t^2 + 4*(q-a)^2/t^2 := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < t^2)]
    nlinarith [sq_nonneg (t^2 - 2*|q-a|),sq_abs (q-a)]
  have hd : (q-a)^2 ≤ (q-a)^2/t^2 := by
    apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have hx : -((q-a)*(y-a-t*f)) ≤ |q-a| * 2 := (neg_le_abs ((q-a)*(y-a-t*f))).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  have hs : (t*f)^2 ≤ t^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_abs f,abs_nonneg f])
  simp only [div_eq_mul_inv] at he hd ⊢
  linarith

def testResidual (x : ℕ) (A f : ℕ → ℝ) :=
  meanOn x (fun j => (plus j - A j)*f j)

theorem perturb_bound {x g : ℕ} (hp : 0 < mass x (x^2))
    {A : ℕ → ℝ} (ha : ∀ j, A j ∈ Set.Icc (0:ℝ) 1)
    (Q P : Predictor g) (hf : ∀ j, |P.run j| ≤ 1)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    mse x (Q.perturb P t).run + 2*t*testResidual x A P.run ≤
      mse x A + 2*t^2 + 5*squareGap x Q.run A/t^2 := by
  have hy (j) : plus j ∈ Set.Icc (0:ℝ) 1 := by unfold plus; split <;> norm_num
  unfold mse testResidual squareGap meanOn
  rw [← mul_div_assoc,← add_div,← mul_div_assoc,div_right_comm _ (mass x (x^2)),
    ← mul_div_cancel_right₀ (2*t^2) hp.ne',← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  unfold weightedSum mass
  rw [mul_sum,mul_sum,mul_sum,sum_div,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  dsimp only
  rw [Predictor.perturb_run]
  convert mul_le_mul_of_nonneg_left
    (quadratic (hy (i+1)) (ha (i+1)) (q := Q.run (i+1)) (hf (i+1)) ht hu)
    (by positivity : 0 ≤ 1/((i:ℝ)+1)) using 1 <;> ring

namespace RemoteBias
variable {X : ℕ → ℕ} {S : StableWindows X} (B : RemoteBias S)

theorem one_side {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) {g : ℕ}
    (hg : S.remoteLoss - t^2 < S.optimal g) (P : Predictor g)
    (hf : ∀ j, |P.run j| ≤ 1) :
    ∀ᶠ n in atTop, testResidual (X n) (B.A n) P.run < 3*t := by
  obtain ⟨Q,hQ⟩ := B.approximate (t^2*t^2/5) (by positivity) g
  have hl := (tendsto_order.mp (Predictor.loss_limit S (Q.perturb P t))).1
    (S.remoteLoss - t^2) (hg.trans_le (S.lower _))
  have hh := (tendsto_order.mp B.optimal).2 (S.remoteLoss + t^2) (by linarith [sq_pos_of_pos ht])
  filter_upwards [S.positive,hQ,hl,hh] with n hn hq h1 h2
  have hd : 5*squareGap (X n) Q.run (B.A n)/t^2 < t^2 := by
    rw [div_lt_iff₀ (by positivity : 0 < t^2)]
    linarith
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith [perturb_bound hn (B.unit n) Q P hf ht hu,sq_pos_of_pos ht]

/-- The gap is uniform over all bounded finite tests. The starting
window may depend on the test and its history length. -/
theorem residual {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ P : Predictor g, (∀ j, |P.run j| ≤ 1) →
      ∀ᶠ n in atTop, |testResidual (X n) (B.A n) P.run| < ε := by
  let t := min (ε/3) 1
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := min_le_right _ _
  have hs : 3*t ≤ ε := by linarith [show t ≤ ε/3 from min_le_left _ _]
  filter_upwards [(tendsto_order.mp S.optimal_tends).1 (S.remoteLoss-t^2)
    (sub_lt_self _ (sq_pos_of_pos ht))] with g hg
  intro P hf
  let N : Predictor g := ⟨P.k,fun z => -P.read z⟩
  have hn (j) : |N.run j| ≤ 1 := by simpa [N,Predictor.run] using hf j
  filter_upwards [B.one_side ht hu hg P hf,B.one_side ht hu hg N hn] with n h1 h2
  have eq : testResidual (X n) (B.A n) N.run = -testResidual (X n) (B.A n) P.run := by
    simp only [testResidual,meanOn,N,Predictor.run,weightedSum,mul_neg,sum_neg_distrib,neg_div]
  rw [eq] at h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end RemoteBias
end
end Liouville.Residues
