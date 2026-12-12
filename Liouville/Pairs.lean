import Liouville.Digits
import Mathlib.Tactic.FinCases

/-! Square multipliers preserve both digits of a pair. -/
namespace Liouville

theorem sign_mul_square (m t : ℕ) (hm : m ≠ 0) (ht : t ≠ 0) :
    sign (m * t^2) = sign m := by
  unfold sign
  rw [omega_mul hm (pow_ne_zero 2 ht), sq, omega_mul ht ht, pow_add,
    ← two_mul, pow_mul]
  norm_num

theorem bit_eq_of_sign {m n : ℕ} (h : sign (m+1) = sign (n+1)) : bit m = bit n := by
  rw [sign_bit,sign_bit] at h
  have hv : ((bit m).val : ℝ) = (bit n).val := by linarith
  exact Fin.ext (by exact_mod_cast hv)

def jump (n : ℕ) : ℕ := (n+1) * (4*(n+1)+3)^2 - 1

theorem jump_index (n : ℕ) : jump n + 1 = (n+1) * (4*(n+1)+3)^2 :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem jump_gt (n : ℕ) : n < jump n := by
  have h : 1 < (4*(n+1)+3)^2 := by
    nlinarith [show 2 ≤ 4*(n+1)+3 by omega]
  have hm := Nat.mul_lt_mul_of_pos_left h (show 0 < n+1 by omega)
  rw [mul_one] at hm
  have := jump_index n
  omega

theorem jump_pair (n : ℕ) :
    bit (jump n) = bit n ∧ bit (jump n+1) = bit (n+1) := by
  constructor
  · apply bit_eq_of_sign
    rw [jump_index, sign_mul_square _ _ (by omega) (by omega)]
  · apply bit_eq_of_sign
    rw [jump_index, show (n+1) * (4*(n+1)+3)^2 + 1 =
        (n+1+1) * (4*(n+1)+1)^2 by ring]
    exact sign_mul_square _ _ (by omega) (by omega)

theorem pair_later (n N : ℕ) :
    ∃ t ≥ N, bit t = bit n ∧ bit (t+1) = bit (n+1) := by
  induction N with
  | zero => exact ⟨n,Nat.zero_le _,rfl,rfl⟩
  | succ N ih =>
    obtain ⟨t,ht,h₁,h₂⟩ := ih
    exact ⟨jump t, by have := jump_gt t; omega,
      (jump_pair t).1.trans h₁, (jump_pair t).2.trans h₂⟩

theorem pair_seed (a b : Bit) : ∃ n, bit n = a ∧ bit (n+1) = b := by
  have hp (p : ℕ) (h : Nat.Prime p) : omega p = 1 := by
    simp [omega, Nat.primeFactorsList_prime h]
  have o1 : omega 1 = 0 := by simp [omega]
  have o2 := hp 2 (by decide)
  have o3 := hp 3 (by decide)
  have o5 := hp 5 (by decide)
  have o4 : omega 4 = 2 := by
    rw [show 4 = 2*2 by decide, omega_mul (by decide) (by decide),o2]
  have o9 : omega 9 = 2 := by
    rw [show 9 = 3*3 by decide, omega_mul (by decide) (by decide),o3]
  have o10 : omega 10 = 2 := by
    rw [show 10 = 2*5 by decide, omega_mul (by decide) (by decide),o2,o5]
  fin_cases a <;> fin_cases b
  · exact ⟨8, by constructor <;> apply Fin.ext <;> norm_num [bit, o1, o2, o3, o4, o9, o10]⟩
  · exact ⟨0, by constructor <;> apply Fin.ext <;> norm_num [bit, o1, o2, o3, o4, o9, o10]⟩
  · exact ⟨2, by constructor <;> apply Fin.ext <;> norm_num [bit, o1, o2, o3, o4, o9, o10]⟩
  · exact ⟨1, by constructor <;> apply Fin.ext <;> norm_num [bit, o1, o2, o3, o4, o9, o10]⟩

theorem all_pairs (w : Fin 2 → Bit) (N : ℕ) :
    ∃ t ≥ N, ∀ i : Fin 2, Real.digits number 2 (t+i.val) = w i := by
  obtain ⟨n,ha,hb⟩ := pair_seed (w 0) (w 1)
  obtain ⟨t,ht,h₁,h₂⟩ := pair_later n N
  refine ⟨t,ht,fun i => ?_⟩
  rw [digits_number]
  fin_cases i
  · exact h₁.trans ha
  · exact h₂.trans hb

end Liouville
