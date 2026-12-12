import Liouville.Fixed

/-! Entropy decrement on the index j of the prime interval (2^j, 2^(j+1)].
A second dyadic subdivision, now of the indices j, avoids harmonic asymptotics. -/
namespace Liouville
noncomputable section

/-- The potential includes the constant in the squared discrepancy estimate
and a tail sum of translation errors. The score is the prime-step test. -/
structure Bands (base ε : ℝ) where
  start : ℕ
  blocks : ℕ
  pos : 0 < start
  potential : ℕ → ℝ
  score : ℕ → ℝ
  deviation : ℕ → ℝ
  budget : potential start - potential (start * 2^blocks) < blocks * ε^2 / 8
  comparison : ∀ j, start ≤ j → j < start * 2^blocks →
    score j ≤ base + ε/2 + deviation j
  discrepancy : ∀ j, start ≤ j → j < start * 2^blocks →
    deviation j ^ 2 ≤ j * (potential j - potential (j+1))

namespace Bands
variable {b ε : ℝ} (A : Bands b ε)

theorem block_loss (he : 0 < ε) (n : ℕ) (lo : A.start ≤ n)
    (hi : n*2 ≤ A.start * 2^A.blocks)
    (bad : ∀ j, n ≤ j → j < n*2 → b + ε < A.score j) :
    ε^2 / 8 ≤ A.potential n - A.potential (n*2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast A.pos.trans_le lo
  have sum (m : ℕ) (hm : m ≤ n) :
      m * (ε^2 / 4) ≤ (n:ℝ)*2 * (A.potential n - A.potential (n+m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hj : n+m < n*2 := by omega
      have h := A.comparison (n+m) (by omega) (by omega)
      have hd := A.discrepancy (n+m) (by omega) (by omega)
      have hs : ε^2/4 ≤ A.deviation (n+m)^2 := by
        nlinarith [bad (n+m) (by omega) hj]
      have hpos : 0 < A.potential (n+m) - A.potential (n+m+1) := by
        exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : 0 < ε^2/4)
          (hs.trans hd)) (by positivity)
      have hj' : ((n+m:ℕ):ℝ) ≤ n*2 := by exact_mod_cast hj.le
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith [ih (by omega), mul_le_mul_of_nonneg_right hj' hpos.le]
  have h := sum n le_rfl
  rw [← Nat.mul_two] at h
  apply le_of_mul_le_mul_left _ hn
  linarith

theorem select (he : 0 < ε) :
    ∃ j, A.start ≤ j ∧ j < A.start * 2^A.blocks ∧ A.score j ≤ b + ε := by
  by_contra! bad
  have h (m : ℕ) (hm : m ≤ A.blocks) :
      m * ε^2 / 8 ≤ A.potential A.start - A.potential (A.start * 2^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have lo : A.start ≤ A.start * 2^m :=
        Nat.le_mul_of_pos_right _ (by positivity)
      have hi : A.start * 2^m * 2 ≤ A.start * 2^A.blocks := by
        rw [Nat.mul_assoc, ← pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
      have hh := A.block_loss he _ lo hi
        (fun j hj hk => bad j (lo.trans hj) (hk.trans_le hi))
      rw [Nat.cast_succ, pow_succ (2:ℕ) m, ← Nat.mul_assoc]
      linarith [ih (by omega)]
  exact A.budget.not_ge (h _ le_rfl)

end Bands
end
end Liouville
