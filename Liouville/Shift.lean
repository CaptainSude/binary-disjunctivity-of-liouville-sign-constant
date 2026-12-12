import Liouville.Window

namespace Liouville.Residues
open Finset
noncomputable section

theorem shift_bound (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (X Y r : ℕ) :
    |weightedSum X Y (fun n => f (n+r)) - weightedSum X Y f| ≤
      (1/((X:ℝ)+1)) * ((2*r:ℕ):ℝ) := by
  let g (i : ℕ) := f (X+i+1)
  have h (n : ℕ) : |∑ i ∈ range n, (g (i+r) - g i)| ≤ ((2*r:ℕ):ℝ) := by
    have e := sum_range_add g r n
    rw [Nat.add_comm r n,sum_range_add] at e
    simp_rw [Nat.add_comm r] at e
    rw [sum_sub_distrib,show (∑ i ∈ range n, g (i+r)) - ∑ i ∈ range n, g i =
        (∑ i ∈ range r, g (n+i)) - ∑ i ∈ range r, g i by linarith]
    have b (k : ℕ) : |∑ i ∈ range r, g (k+i)| ≤ r := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa [g] using sum_le_sum (s := range r) (fun i _ => hf (X+(k+i)+1))
    have b0 := b 0
    simp only [zero_add] at b0
    push_cast
    exact (abs_sub _ _).trans (by linarith [b n])
  let w (i : ℕ) := 1/(((X+i:ℕ):ℝ)+1)
  have hw : Antitone w := by
    intro a b hab
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hab X) 1
  have he := weighted w hw (fun i => by unfold w; positivity) h (Y-X)
  unfold weightedSum
  rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,← sum_sub_distrib]
  simp_rw [← mul_sub]
  simpa only [g,w,Nat.add_zero,← Nat.add_assoc,Nat.add_right_comm _ r 1] using he

theorem weighted_error {X Y : ℕ} {f g : ℕ → ℝ} {δ : ℝ}
    (h : ∀ n, |f n - g n| ≤ δ) :
    |weightedSum X Y f - weightedSum X Y g| ≤ mass X Y * δ := by
  unfold weightedSum mass
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/((i:ℝ)+1))]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem average_error {X Y B : ℕ} (hb : 0 < B) (f : ℕ → ℝ) (g : Fin B → ℕ → ℝ)
    (δ : ℝ) (h : ∀ i, |weightedSum X Y (g i) - weightedSum X Y f| ≤ δ) :
    |weightedSum X Y (fun n => (∑ i, g i n) / B) - weightedSum X Y f| ≤ δ := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast hb
  have eq : weightedSum X Y (fun n => (∑ i, g i n) / B) =
      (∑ i, weightedSum X Y (g i)) / B := by
    unfold weightedSum
    simp_rw [← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
    rw [sum_comm]
  rw [eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => h i))
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] {B : ℕ}

def indicator (p : I → ℕ) (j n : ℕ) := event j (fun k => p k ∣ n)
def single (p : I → ℕ) (j : ℕ) (V : ℕ → ℝ) (n : ℕ) :=
  V n * (indicator p j n - rowMean p j 0)

theorem score_error (p : I → ℕ) (hp : ∀ k, 0 < p k) (hb : ∀ k, B ≤ p k)
    (hB : 0 < B) (A : Book I C B) (j : ℕ)
    (ht : ∀ i x, A.test i x = countTest p j i.val x)
    (V : ℕ → ℝ) (hv : ∀ n, |V n| ≤ 1) (code : ℕ → C) (δ : ℝ)
    (hcode : ∀ n i, |A.label (code n) i - V (n+i.val)| ≤ δ) (X Y : ℕ) :
    |weightedSum X Y (fun n => A.score (code n) (actualBlock p B n)) -
      weightedSum X Y (single p j V)| ≤
      mass X Y * δ + (1/((X:ℝ)+1)) * ((2*B:ℕ):ℝ) := by
  let g := fun (i : Fin B) (n : ℕ) =>
    A.label (code n) i * A.test i (actualBlock p B n i)
  apply average_error hB (single p j V) g
  intro i
  have hsingle (n : ℕ) : |single p j V n| ≤ 1 := by
    rw [single,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv n)).trans
      (count_bound p hp j 0 (fun k => p k ∣ n))
  have he (n : ℕ) : |g i n - single p j V (n+i.val)| ≤ δ := by
    have eq : A.test i (actualBlock p B n i) =
        indicator p j (n+i.val) - rowMean p j 0 := by
      rw [ht,countTest,rowMean_eq p j i.val (fun k => i.isLt.trans_le (hb k))]
      rfl
    unfold g single
    rw [← eq,← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (A.bounded _ _)).trans (hcode n i)
  refine (abs_sub_le _ (weightedSum X Y (fun n => single p j V (n+i.val))) _).trans
    (add_le_add (weighted_error he) ((shift_bound _ hsingle X Y i.val).trans ?_))
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ i.isLt.le)) (by positivity)
end
end Liouville.Residues
