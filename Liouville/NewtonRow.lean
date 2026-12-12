import Liouville.EqualSide
namespace Liouville.Subgrid
open Finset Interval
noncomputable section
variable {k : ℕ}

def differences : ℕ → BoxTest k → Prop
  | 0, F => ∀ x, F x = 0
  | r+1, F => ∀ h : Fin k → ℕ, differences r (fun x => F (x+h)-F x)

def delta (h : Fin k → ℕ) : ℕ → BoxTest k → BoxTest k
  | 0, F => F
  | i+1, F => delta h i (fun x => F (x+h)-F x)

theorem differences_zero (r : ℕ) {F : BoxTest k} (h : ∀ x, F x = 0) : differences r F := by
  induction r generalizing F with
  | zero => exact h
  | succ r ih =>
    rw [differences]
    intro v
    exact ih (fun x => by simp [h])

theorem delta_degree (u : Fin k → ℕ) (i : ℕ) {r : ℕ} {F : BoxTest k}
    (hf : differences r F) : differences (r-i) (delta u i F) := by
  induction i generalizing r F with
  | zero => simpa only [delta,Nat.sub_zero]
  | succ i ih =>
    rw [delta]
    cases r with
    | zero =>
      rw [differences] at hf
      simpa using ih (r := 0) (F := fun x => F (x+u)-F x)
        (differences_zero 0 (fun x => by simp [hf]))
    | succ r =>
      rw [differences] at hf
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (hf u)

theorem newton_step (u : Fin k → ℕ) (x : Fin k → ℕ) (n : ℕ) (F : BoxTest k) :
    F (fun i => x i + n*u i) =
      ∑ j ∈ range (n+1), delta u j F x * (n.choose j:ℝ) := by
  induction n generalizing F with
  | zero => simp [delta]
  | succ n ih =>
    let D := fun y => F (y+u) - F y
    have h : F (fun i => x i + (n+1)*u i) =
        D (fun i => x i + n*u i) + F (fun i => x i+n*u i) := by
      unfold D
      rw [sub_add_cancel]
      congr 1
      funext i
      simp [Nat.succ_mul,add_assoc]
    rw [h,ih D,ih F,sum_range_succ' (fun j => delta u j F x * ((n+1).choose j:ℝ))]
    simp only [Nat.choose_succ_succ,Nat.cast_add,mul_add,sum_add_distrib,Nat.choose_zero_right,
      Nat.cast_one,mul_one,delta]
    have hh := sum_range_succ' (fun j => delta u j F x * (n.choose j:ℝ)) n
    have hz := sum_range_succ (fun j => delta u (j+1) F x * (n.choose (j+1):ℝ)) n
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero,mul_zero,add_zero] at hz
    rw [hh,← hz]
    simp [D,delta,add_assoc]

theorem newton_row (u : Fin k → ℕ) (x : Fin k → ℕ) (n : ℕ) {F : BoxTest k}
    {r d : ℕ} (hr : r ≤ d+1) (hf : differences r F) :
    F (fun i => x i + n*u i) =
      ∑ j : Fin (d+1), delta u j.val F x * (n.choose j.val:ℝ) := by
  rw [newton_step u x n F,Fin.sum_univ_eq_sum_range (fun j => delta u j F x * (n.choose j:ℝ))]
  rcases le_total n d with h|h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega : n < j)]
    simp
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro j _ hj
  have hzero := delta_degree u j hf
  rw [Nat.sub_eq_zero_of_le (by simp only [mem_range] at hj; omega : r ≤ j),differences] at hzero
  rw [hzero,zero_mul]

end
end Liouville.Subgrid
