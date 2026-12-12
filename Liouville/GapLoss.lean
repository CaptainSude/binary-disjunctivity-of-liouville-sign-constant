import Liouville.ConditionalMean
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section
variable {X : ℕ → ℕ} (S : StableWindows X)

namespace Predictor
variable {g : ℕ}

def loss (P : Predictor g) := (P.mse_limit S).choose

theorem loss_limit (P : Predictor g) :
    Tendsto (fun n => mse (X n) P.run) atTop (𝓝 (loss S P)) :=
  (P.mse_limit S).choose_spec

theorem shift_loss (P : Predictor g) {b : ℕ} (hb : b ≤ g) :
    loss S (P.shift hb) = loss S P := by
  apply tendsto_nhds_unique (loss_limit S (P.shift hb))
  rw [shift_run]
  exact loss_limit S P

theorem loss_nn (P : Predictor g) : 0 ≤ loss S P := by
  apply ge_of_tendsto (loss_limit S P)
  filter_upwards [S.positive] with n hn
  apply div_nonneg _ hn.le
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)

theorem improve (P : Predictor g) : ∃ Q : Predictor g,
    loss S Q ≤ loss S P ∧ (∀ j, Q.run j ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Calibrated X Q ε n := by
  obtain ⟨L⟩ := S.current_law (P.k+g+1)
  refine ⟨L.predictor,?_,fun j => L.bias_unit _,fun _ h => L.calibrated S h⟩
  rw [tendsto_nhds_unique (loss_limit S P) (L.mse_tends S P.read),
      tendsto_nhds_unique (loss_limit S L.predictor) (L.mse_tends S L.bias)]
  exact L.minimize _

end Predictor
namespace StableWindows
open Predictor
variable {g : ℕ}

def optimal (g : ℕ) := sInf (Set.range (fun P : Predictor g => Predictor.loss S P))

theorem lower (P : Predictor g) : S.optimal g ≤ Predictor.loss S P := by
  apply csInf_le _ (Set.mem_range_self P)
  refine ⟨0,?_⟩
  rintro _ ⟨Q,rfl⟩
  exact loss_nn S Q

theorem increasing_loss : Monotone S.optimal := by
  intro i j hij
  letI : Nonempty (Predictor j) := ⟨⟨0,fun _ => 0⟩⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨P,rfl⟩
  exact (S.lower (P.shift hij)).trans_eq (shift_loss S P hij)

theorem optimal_bound (g : ℕ) : S.optimal g ≤ 1 := by
  let P : Predictor g := ⟨0,fun _ => 0⟩
  refine (S.lower P).trans (le_of_tendsto (loss_limit S P) ?_)
  filter_upwards [S.positive] with n hn
  apply (div_le_iff₀ hn).mpr
  rw [one_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (by positivity)
  dsimp only [P,run,plus]
  split <;> norm_num

def remoteLoss := sSup (Set.range S.optimal)

theorem optimal_tends : Tendsto S.optimal atTop (𝓝 S.remoteLoss) := by
  have hb : BddAbove (Set.range S.optimal) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,rfl⟩
    exact S.optimal_bound i
  apply tendsto_order.mpr
  constructor
  · intro b h
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (Set.range_nonempty S.optimal) h
    filter_upwards [eventually_ge_atTop i] with n hn
    exact hi.trans_le (S.increasing_loss hn)
  · intro b h
    exact Eventually.of_forall fun n => (le_csSup hb (Set.mem_range_self n)).trans_lt h

theorem near_best (g : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ P : Predictor g, Predictor.loss S P < S.optimal g + ε ∧
      (∀ j, P.run j ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, Calibrated X P δ n := by
  letI : Nonempty (Predictor g) := ⟨⟨0,fun _ => 0⟩⟩
  obtain ⟨_,⟨P,rfl⟩,hP⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty (fun P : Predictor g => Predictor.loss S P))
    (show S.optimal g < S.optimal g + ε by linarith)
  obtain ⟨Q,hQ,hb,hc⟩ := improve S P
  exact ⟨Q,hQ.trans_lt hP,hb,hc⟩

end StableWindows
end
end Liouville.Residues
