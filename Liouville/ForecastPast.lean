import Liouville.Calibration
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

theorem forecast_average {x : ℕ} (hx : 0 < mass x (x^2)) {a r : ℝ} (hr : 0 < r)
    (ha : a+r+r < 1/2) (p q : ℕ → ℝ) :
    cover x (forecast a ∘ p) ≤ cover x (forecast (a+r) ∘ q) + squareGap x q p/r^2 ∧
    diff x (forecast (a+r) ∘ q) (forecast (a+r+r) ∘ p) ≤
      cover x (forecast (a+r+r) ∘ p) - cover x (forecast (a+r) ∘ q) + 2*(squareGap x q p/r^2) := by
  unfold cover squareGap meanOn diff weightedSum
  rw [div_right_comm _ (mass x (x^2)) (r^2),← add_div,← mul_div_assoc,← sub_div,← add_div]
  constructor
  · apply div_le_div_of_nonneg_right _ hx.le
    rw [sum_div,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [mul_div_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (forecast_compare hr ha).1 (by positivity)
  · apply div_le_div_of_nonneg_right _ hx.le
    rw [sum_div,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_sub,mul_div_assoc,mul_left_comm 2,← mul_add]
    exact mul_le_mul_of_nonneg_left (forecast_compare hr ha).2 (by positivity)

namespace RemoteBias
variable {X : ℕ → ℕ} {S : StableWindows X} (B : RemoteBias S)

theorem past {η : ℝ} (half : η < 1/2) (cont : ContinuousAt B.F η) :
    PastApprox X (predictions B.A η) := by
  intro ε he g
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp cont (ε/5) (by positivity)
  let r := δ/4
  let a := η - 2*r
  have hr : 0 < r := by unfold r; positivity
  have ha : a+r+r = η := by unfold a; ring
  have hf := hc (x := a) (by rw [Real.dist_eq,abs_lt]; unfold a r; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at hf
  obtain ⟨P,hP⟩ := B.approximate ((ε/5)*r^2) (by positivity) g
  let f := forecast (a+r) ∘ P.read
  let v : Tape := forecast (a+r) ∘ P.run
  let h := fun z : Signs (P.k+g) => f (fun i => z ⟨i.val,by omega⟩)
  have eq : v = h ∘ earlier 0 (P.k+g) 0 := by
    funext j
    change f (earlier 0 P.k g j) = f _
    apply congrArg f
    funext i
    dsimp only [earlier]
  obtain ⟨c,ht⟩ := S.finite_limit _ h
  rw [← eq] at ht
  have hgap : ∀ᶠ n in atTop, squareGap (X n) P.run (B.A n)/r^2 < ε/5 :=
    hP.mono fun n h => (div_lt_iff₀ (by positivity : 0 < r^2)).mpr h
  have hm : B.F a ≤ c + ε/5 := by
    have hl : Tendsto (fun n => cover (X n) v + ε/5) atTop (𝓝 (c+ε/5)) :=
      ht.add_const _
    rw [← hl.limsup_eq]
    apply limsup_le_limsup _ (B.lower a) hl.isBoundedUnder_le
    filter_upwards [S.positive,hgap] with n hn hg
    exact (forecast_average hn hr (ha.trans_lt half) (B.A n) P.run).1.trans
      (add_le_add_left hg.le _)
  refine ⟨P.k,f,?_⟩
  filter_upwards [S.positive,hgap,(tendsto_order.mp ht).1 (c-ε/10) (by linarith),
    eventually_lt_of_limsup_lt (show B.F η < B.F η + ε/10 by linarith) (B.upper η)]
    with n hn hg hl hu
  rw [mul_comm]
  apply (div_le_iff₀ hn).mp
  have hh := (forecast_average hn hr (ha.trans_lt half) (B.A n) P.run).2
  rw [ha] at hh
  refine hh.trans ?_
  change c-ε/10 < cover (X n) (forecast (a+r) ∘ P.run) at hl
  change cover (X n) (forecast η ∘ B.A n) < B.F η + ε/10 at hu
  linarith [hf.1]

end RemoteBias
end
end Liouville.Residues
