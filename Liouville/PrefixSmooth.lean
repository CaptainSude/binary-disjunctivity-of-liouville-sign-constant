import Liouville.FewShort
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

def raw (f : Row) (H x : ℕ) := ∑ i ∈ range H, f (x+1+i)
def volume (f : Row) (M H x : ℕ) := ∑ i ∈ range H, |raw f M (x+i)|

theorem raw_unit {f : Row} (hf : ∀ t, |f t| ≤ 1) (H x : ℕ) :
    |raw f H x| ≤ H := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := range H) fun i _ => hf (x+1+i)

theorem raw_shift {f : Row} (hf : ∀ t, |f t| ≤ 1) (x h k : ℕ) :
    |raw f h x - raw f h (x+k)| ≤ 2*k := by
  have add (a b : ℕ) : raw f (a+b) x = raw f a x + raw f b (x+a) := by
    rw [raw,sum_range_add,raw,raw]
    congr 1
    exact sum_congr rfl fun i _ => congrArg f (by omega)
  have e := add h k
  rw [Nat.add_comm,add] at e
  rw [show raw f h x - raw f h (x+k) = raw f k x - raw f k (x+h) by linarith]
  exact (abs_sub _ _).trans (by linarith [raw_unit hf k x,raw_unit hf k (x+h)])

theorem raw_swap (f : Row) (x M h : ℕ) :
    ∑ k ∈ range M, raw f h (x+k) = ∑ i ∈ range h, raw f M (x+i) := by
  unfold raw
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun k _ => congrArg f (by omega)

theorem prefix_volume {f : Row} (hf : ∀ t, |f t| ≤ 1) {h H : ℕ} (hh : h ≤ H) (M x : ℕ) :
    (M:ℝ)* |raw f h x| ≤ volume f M H x + M*(2*(M:ℝ)) := by
  have hs : |∑ k ∈ range M, (raw f h x - raw f h (x+k))| ≤ (M:ℝ)*(2*M) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := range M) (fun k hk => (raw_shift hf x h k).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hk).le) (by norm_num : (0:ℝ) ≤ 2)))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,raw_swap] at hs
  have hl := (abs_sub_abs_le_abs_sub _ _).trans hs
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg M)] at hl
  have ht : |∑ i ∈ range h, raw f M (x+i)| ≤ volume f M H x :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono hh) fun _ _ _ => abs_nonneg _)
  linarith

end
end Liouville.Sliding
