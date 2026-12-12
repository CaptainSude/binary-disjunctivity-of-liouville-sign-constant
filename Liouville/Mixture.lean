import Liouville.Tight
import Liouville.Seed

namespace Liouville.Residues
open Finset Filter Topology
noncomputable section
attribute [local instance] Family.fi Family.di

/-- A single representative on the harmonic windows, with its ordinary and
count-slice limits. Slice convergence is stated without division by a rare event. -/
structure Representative (a : ℝ) (L : ℕ → ℝ) where
  F : Family (Real.log 2)
  X : ℕ → ℕ
  Y : ℕ → ℕ
  positive : ∀ n, 0 < mass (X n) (Y n)
  coprime : ∀ n i j, i ≠ j → Nat.Coprime (F.moduli n i) (F.moduli n j)
  negligible : Tendsto (fun n => ((1/((X n:ℝ)+1)) * (∏ i, F.moduli n i : ℕ)) /
    mass (X n) (Y n)) atTop (𝓝 0)
  v : ℕ → ℕ → ℝ
  bounded : ∀ n k, |v n k| ≤ 1
  ordinary : Tendsto (fun n => weightedSum (X n) (Y n) (fun k => sign k * v n k) /
    mass (X n) (Y n)) atTop (𝓝 a)
  slice : ∀ j, Tendsto (fun n => weightedSum (X n) (Y n)
    (fun k => sign k * v n k * indicator (F.moduli n) j k) / mass (X n) (Y n))
    atTop (𝓝 (poisson (Real.log 2) j * L j))

namespace Representative
variable {a : ℝ} {L : ℕ → ℝ} (A : Representative a L)

omit A in
theorem finite_bound {I : Type} [Fintype I] (p : I → ℕ) (r X Y : ℕ)
    (hm : 0 < mass X Y) (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) :
    (∑ j ∈ range r, (weightedSum X Y (fun k => g k * indicator p j k) / mass X Y +
      weightedSum X Y (indicator p j) / mass X Y)) ≤
      weightedSum X Y g / mass X Y + 1 := by
  classical
  simp_rw [← add_div,← sum_div]
  rw [div_add_one hm.ne']
  apply div_le_div_of_nonneg_right _ hm.le
  unfold weightedSum mass
  simp_rw [← sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  let w := 1/((i:ℝ)+1)
  have h : 0 ≤ w*g (i+1) + w := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp (hg (i+1))).1
      (by unfold w; positivity : 0 ≤ w)
    linarith
  let c := (univ.filter fun k => p k ∣ i+1).card
  have eq (j : ℕ) : w*(g (i+1)*indicator p j (i+1)) + w*indicator p j (i+1) =
      if c = j then w*g (i+1)+w else 0 := by
    have hi : indicator p j (i+1) = if c = j then 1 else 0 := by
      unfold indicator event flag c
      congr 3
      ext k
      simp
    rw [hi]
    split <;> simp
  change (∑ j ∈ range r, (w*(g (i+1)*indicator p j (i+1)) + w*indicator p j (i+1))) ≤ _
  simp_rw [eq]
  rw [sum_ite_eq]
  split <;> first | exact le_rfl | exact h

include A in
theorem lower {b : ℝ} (hb : ∀ j, b ≤ L j) : b ≤ a := by
  let q := poisson (Real.log 2)
  have h (r : ℕ) : ∑ j ∈ range r, q j * (b+1) ≤ a + 1 := by
    have ht := tendsto_finset_sum (range r) (fun j _ =>
      (A.slice j).add (A.F.harmonic_limit A.coprime A.X A.Y A.positive A.negligible j))
    have he := le_of_tendsto_of_tendsto ht (A.ordinary.add_const 1)
      (Eventually.of_forall fun n => finite_bound (A.F.moduli n) r _ _ (A.positive n)
        (fun k => sign k * A.v n k) (fun k => by
          rw [abs_mul,sign_abs,one_mul]; exact A.bounded n k))
    refine le_trans (sum_le_sum ?_) he
    intro j _
    have hn : 0 ≤ q j := by
      unfold q poisson
      have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
      positivity
    rw [mul_add,mul_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hb j) hn) _
  have hs := (A.F.probability.mul_right (b+1)).tendsto_sum_nat
  have he := le_of_tendsto hs (Eventually.of_forall h)
  linarith
end Representative
end
end Liouville.Residues
