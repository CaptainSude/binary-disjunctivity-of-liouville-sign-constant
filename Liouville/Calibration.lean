import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Liouville.RemoteBias

namespace Liouville.Residues
open Filter Topology Finset Classical
noncomputable section

def direction (η p : ℝ) : ℝ := if p < η then 1 else if 1-p < η then -1 else 0

theorem error_identity (η p : ℝ) (j : ℕ) :
    miss (forecast η p) (if forecast η p = truth j then forecast η p else 0) -
      risk η p = (plus j - p) * direction η p := by
  unfold forecast truth plus direction risk
  split_ifs <;> norm_num [miss, show (2:Label) ≠ 0 by decide] <;> first | ring1 | grind

namespace RemoteBias
variable {X : ℕ → ℕ} {S : StableWindows X} (B : RemoteBias S)

theorem calibration (η : ℝ) :
    Tendsto (fun n => errors X (predictions B.A η) n -
      expectedRisk (X n) η (B.A n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [B.tests ε he] with n hn
  have hd (p) : |direction η p| ≤ 1 := by unfold direction; split_ifs <;> norm_num
  rw [Real.dist_eq,sub_zero]
  unfold errors diff expectedRisk
  rw [← sub_div]
  refine lt_of_eq_of_lt ?_ (hn _ hd)
  unfold meanOn weightedSum
  rw [← sum_sub_distrib]
  congr 2
  apply sum_congr rfl
  intro j _
  rw [← mul_sub]
  exact congrArg _ (error_identity η (B.A n (j+1)) (j+1))

def F (η : ℝ) := limsup (fun n => cover (X n) (predictions B.A η n)) atTop

theorem upper (η : ℝ) : IsBoundedUnder (· ≤ ·) atTop
    (fun n => cover (X n) (predictions B.A η n)) :=
  isBoundedUnder_of_eventually_le (a := 1) (S.positive.mono fun _ h => (cover_unit h _).2)

theorem lower (η : ℝ) : IsCoboundedUnder (· ≤ ·) atTop
    (fun n => cover (X n) (predictions B.A η n)) :=
  (isBoundedUnder_of_eventually_ge (a := 0) (S.positive.mono fun _ h => (cover_unit h _).1)).isCoboundedUnder_le

theorem monotone : Monotone B.F := by
  intro a b hab
  refine limsup_le_limsup ?_ (B.lower a) (B.upper b)
  filter_upwards [S.positive] with n hn
  apply cover_mono hn
  intro j
  dsimp only [predictions,forecast,markedSite]
  split_ifs <;> first | norm_num1; done | grind

theorem threshold {b : ℝ} (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η < b ∧ ContinuousAt B.F η := by
  let T := {x | ¬ContinuousAt B.F x}
  have hc : T.Countable := B.monotone.countable_not_continuousAt
  have hd : Dense (⋂ x ∈ T, ({x} : Set ℝ)ᶜ) :=
    dense_biInter_of_isOpen (fun x _ => isOpen_compl_singleton) hc
      (fun x _ => dense_compl_singleton x)
  obtain ⟨η,hη,h⟩ := hd.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.mpr hb)
  refine ⟨η,hη.1,hη.2,?_⟩
  by_contra he
  exact (Set.mem_iInter₂.mp h η he) rfl

end RemoteBias

theorem nested_forecast {a p q r : ℝ} (_hr : 0 < r) (ha : a+r < 1/2)
    (hd : |p-q| < r) :
    forecast a p = 0 ∨ forecast a p = forecast (a+r) q := by
  obtain ⟨h1,h2⟩ := abs_lt.mp hd
  unfold forecast
  split_ifs <;> first | left; rfl | right; rfl | exfalso; linarith

theorem forecast_compare {a p q r : ℝ} (hr : 0 < r) (ha : a+r+r < 1/2) :
    markedSite (forecast a p) ≤ markedSite (forecast (a+r) q) + (q-p)^2/r^2 ∧
    miss (forecast (a+r) q) (forecast (a+r+r) p) ≤
      markedSite (forecast (a+r+r) p) - markedSite (forecast (a+r) q) + 2*((q-p)^2/r^2) := by
  have h0 : 0 ≤ (q-p)^2/r^2 := by positivity
  by_cases h : |q-p| < r
  · constructor
    · have hh := nested_forecast (a := a) hr (by linarith)
        (show |p-q| < r by rwa [abs_sub_comm])
      rcases hh with e|e <;> rw [e] <;> unfold markedSite <;> split_ifs <;> first | linarith | grind
    · rcases nested_forecast hr ha h with e|e <;> rw [e] <;>
        unfold miss markedSite <;> split_ifs <;> first | linarith | grind
  · have h1 : 1 ≤ (q-p)^2/r^2 := by
      apply (one_le_div (by positivity : 0 < r^2)).mpr
      nlinarith [le_of_not_gt h,sq_abs (q-p)]
    constructor <;> simp only [markedSite,miss] <;> split_ifs <;> linarith

end
end Liouville.Residues
