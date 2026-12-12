import Liouville.Poisson
import Liouville.Shift

namespace Liouville.Residues
open Finset Filter Topology
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {p : I → ℕ}

theorem harmonic_count (hp : ∀ i, 0 < p i) (hc : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (j X Y : ℕ) :
    |weightedSum X Y (indicator p j) - mass X Y * rowMean p j 0| ≤
      (1/((X:ℝ)+1)) * (∏ i, p i : ℕ) := by
  let P := ∏ i, p i
  have hP : 0 < P := prod_pos (fun i _ => hp i)
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hP
  have per (n : ℕ) : indicator p j (n+P) = indicator p j n := by
    apply congrArg (event j)
    funext k
    exact propext (Nat.dvd_add_iff_left (dvd_prod_of_mem p (mem_univ k))).symm
  have eq : ∑ n ∈ range P, indicator p j n = P * rowMean p j 0 := by
    let e := period p hp hc
    have he : Fintype.card (Rows p) = P := by
      rw [← Fintype.card_congr e,Fintype.card_fin]
    rw [rowMean,he,mul_div_cancel₀ _ hp'.ne',← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv e
    intro n
    apply congrArg (event j)
    funext k
    exact propext Nat.dvd_iff_mod_eq_zero
  exact harmonic_window hP per _ eq (fun n => count_bound p hp j 0
    (fun i => p i ∣ n)) X Y

namespace Family
attribute [local instance] fi di
variable {z : ℝ} (A : Family z)

theorem harmonic_limit (coprime : ∀ n i j, i ≠ j →
    Nat.Coprime (A.moduli n i) (A.moduli n j)) (X Y : ℕ → ℕ)
    (hm : ∀ n, 0 < mass (X n) (Y n))
    (negligible : Tendsto (fun n => ((1/((X n:ℝ)+1)) * (∏ i, A.moduli n i : ℕ)) /
      mass (X n) (Y n)) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => weightedSum (X n) (Y n) (indicator (A.moduli n) j) /
      mass (X n) (Y n)) atTop (𝓝 (poisson z j)) := by
  have hd (n : ℕ) :
      |weightedSum (X n) (Y n) (indicator (A.moduli n) j) / mass (X n) (Y n) -
        rowMean (A.moduli n) j 0| ≤
      ((1/((X n:ℝ)+1)) * (∏ i, A.moduli n i : ℕ)) / mass (X n) (Y n) := by
    rw [div_sub' (hm n).ne',abs_div,abs_of_pos (hm n)]
    exact div_le_div_of_nonneg_right (harmonic_count (A.pos n) (coprime n) j _ _) (hm n).le
  have hl := (A.limit j).sub negligible
  have hu := (A.limit j).add negligible
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · exact Eventually.of_forall fun n => by linarith [(abs_le.mp (hd n)).1]
  · exact Eventually.of_forall fun n => by linarith [(abs_le.mp (hd n)).2]
end Family
end
end Liouville.Residues
