import Liouville.Words

/-! A finite version of the freezing step. Probabilities are in the coordinates
of the desired word. The other orientation exchanges p with 1-p. -/
namespace Liouville
noncomputable section
open Classical
variable {k : ℕ}

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_nn (P : Prop) : 0 ≤ flag P := by
  unfold flag
  split <;> norm_num

/-- Pay for a product either by a marked coordinate or by its value. -/
theorem threshold_product (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i)
    {τ : ℝ} (ht : 0 < τ) :
    1 ≤ (∏ i, p i) / τ^k + ∑ i, flag (p i < τ) := by
  by_cases h : ∃ i, p i < τ
  · obtain ⟨i,hi⟩ := h
    have hs := Finset.single_le_sum (f := fun j => flag (p j < τ))
      (fun j _ => flag_nn _) (Finset.mem_univ i)
    simp only [flag,if_pos hi] at hs
    exact hs.trans (le_add_of_nonneg_left (div_nonneg
      (Finset.prod_nonneg fun j _ => hp j) (by positivity)))
  · push_neg at h
    have he : τ^k ≤ ∏ i, p i := by
      simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin k => τ)
        (fun _ _ => ht.le) (fun i _ => h i)
    exact ((one_le_div (by positivity : 0 < τ^k)).mpr he).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => flag_nn _))

/-- A marked site with a wrong or missing label has either small remote
probability a or pays at least η in the projected first moment. -/
theorem mark_cost {p a τ η : ℝ} (ha : 0 ≤ a) (ht : 0 < τ) (he : 0 < η) (correct : Prop) :
    flag (p < τ) ≤ flag (p < τ ∧ correct) + flag (a < η ∧ ¬correct) +
      (τ + flag (p < τ) * (a - p)) / η := by
  by_cases h : p < τ
  · have h0 : 0 ≤ (τ + (a - p)) / η := div_nonneg (by linarith) he.le
    by_cases hc : correct
    · simp [flag,h,hc]
      linarith
    by_cases hm : a < η
    · simp [flag,h,hc,hm]
      linarith
    · have ht := (one_le_div he).mpr (show η ≤ τ + (a - p) by linarith)
      simpa [flag,h,hc,hm] using ht
  · have h0 := div_nonneg ht.le he.le
    simp [flag,h]
    split <;> linarith

/-- p is the tile probability of a match, a the corresponding remote
probability, and d the partial remote label (true means a match). -/
structure TileRow (k : ℕ) where
  p : Fin k → ℝ
  a : Fin k → ℝ
  d : Fin k → Option Bool
  prob : ∀ i, p i ∈ Set.Icc (0:ℝ) 1
  remote : ∀ i, a i ∈ Set.Icc (0:ℝ) 1

namespace TileRow
variable (R : TileRow k)

def kept (τ : ℝ) := ∑ i, (flag (R.p i < τ ∧ R.d i = some false) +
  flag (1 - R.p i < τ ∧ R.d i = some true))

def margin (η : ℝ) := ∑ i, (flag (R.a i < η ∧ R.d i ≠ some false) +
  flag (1 - R.a i < η ∧ R.d i ≠ some true))

def drift (τ : ℝ) := ∑ i, (flag (R.p i < τ) * (R.a i - R.p i) +
  flag (1 - R.p i < τ) * (R.p i - R.a i))

theorem estimate {τ η : ℝ} (ht : 0 < τ) (he : 0 < η) :
    2 ≤ pairTest R.p / τ^k + R.kept τ + R.margin η + (2*k*τ + R.drift τ)/η := by
  have h := threshold_product R.p (fun i => (R.prob i).1) ht
  have g := threshold_product (fun i => 1 - R.p i)
    (fun i => sub_nonneg.mpr (R.prob i).2) ht
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    add_le_add (mark_cost (p := R.p i) (R.remote i).1 ht he (R.d i = some false))
      (mark_cost (p := 1 - R.p i) (sub_nonneg.mpr (R.remote i).2) ht he
        (R.d i = some true)))
  simp only [show ∀ x y : ℝ, 1 - x - (1 - y) = y - x from fun x y => by ring,
    Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at bound
  unfold pairTest kept margin drift
  simp only [Finset.sum_add_distrib]
  simp only [div_eq_mul_inv] at *
  linarith

end TileRow

structure TileSample (k : ℕ) where
  size : ℕ
  row : Fin size → TileRow k
  wt : Fin size → ℝ
  nn : ∀ r, 0 ≤ wt r
  total : ∑ r, wt r = 1

namespace TileSample
variable (S : TileSample k)

def avg (f : TileRow k → ℝ) := ∑ r, S.wt r * f (S.row r)
def test := S.avg (fun R => pairTest R.p)
def kept (τ : ℝ) := S.avg (fun R => R.kept τ)
def margin (η : ℝ) := S.avg (fun R => R.margin η)
def drift (τ : ℝ) := S.avg (fun R => R.drift τ)

theorem estimate {τ η : ℝ} (ht : 0 < τ) (he : 0 < η) :
    2 ≤ S.test / τ^k + S.kept τ + S.margin η + (2*k*τ + S.drift τ)/η := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    mul_le_mul_of_nonneg_left ((S.row r).estimate ht he) (S.nn r))
  simp only [mul_add, ← mul_div_assoc, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, S.total, one_mul] at h
  exact h

end TileSample
end
end Liouville
