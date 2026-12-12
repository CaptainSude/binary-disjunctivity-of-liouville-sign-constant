import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Canonical base-two digits of the Liouville-sign constant. -/

namespace Liouville
noncomputable section

abbrev Bit := Fin 2

/-- Every finite word occurs beyond every prescribed position. -/
def Disjunctive (x : ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → Bit) (N : ℕ), ∃ n ≥ N,
    ∀ i : Fin k, Real.digits x 2 (n + i.val) = w i

def omega (n : ℕ) : ℕ := n.primeFactorsList.length

def sign (n : ℕ) : ℝ := (-1 : ℝ) ^ omega n

/-- The zero-based digit at i encodes the positive integer i+1. -/
def bit (i : ℕ) : Bit := ⟨omega (i+1) % 2, Nat.mod_lt _ (by decide)⟩

def number : ℝ := Real.ofDigits bit

theorem omega_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    omega (m*n) = omega m + omega n := by
  simpa [omega] using (Nat.perm_primeFactorsList_mul hm hn).length_eq

theorem sign_prime_mul {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    sign (p*n) = -sign n := by
  unfold sign
  rw [omega_mul hp.ne_zero hn, pow_add]
  simp [omega, Nat.primeFactorsList_prime hp]

theorem sign_bit (i : ℕ) : sign (i+1) = 1 - 2 * ((bit i).val : ℝ) := by
  unfold sign bit
  dsimp
  generalize omega (i+1) = m
  have h : (-1 : ℝ)^m = (-1 : ℝ)^(m%2) := by
    conv_lhs => rw [← Nat.mod_add_div m 2, pow_add, pow_mul]
    norm_num
  rw [h]
  rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with he | he <;> norm_num [he]

theorem number_eq_series :
    number = ∑' i : ℕ, (1 - sign (i+1)) / 2^(i+2) := by
  unfold number Real.ofDigits
  apply tsum_congr
  intro i
  rw [sign_bit, Real.ofDigitsTerm]
  norm_num
  ring

theorem later_zero (n : ℕ) : ∃ i, bit (i+n) = 0 := by
  by_cases h : omega (n+1) % 2 = 0
  · exact ⟨0, Fin.ext (by simp [bit,h])⟩
  refine ⟨n+1, Fin.ext ?_⟩
  change omega (n+1+n+1) % 2 = 0
  rw [show n+1+n+1 = 2*(n+1) by omega, omega_mul (by decide) (by omega)]
  have h2 : omega 2 = 1 := by simp [omega, Nat.primeFactorsList_prime Nat.prime_two]
  omega

def tail (a : ℕ → Bit) (n : ℕ) : ℝ := Real.ofDigits (fun i => a (i+n))

theorem shift (a : ℕ → Bit) (n : ℕ) :
    tail a n * 2 = (a n).val + tail a (n+1) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun i => a (i+n)) 1
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, Nat.cast_ofNat,
    pow_one, Nat.add_assoc, Nat.add_comm 1 n] at h
  unfold tail
  linarith

theorem tail_lt (a : ℕ → Bit) (n i : ℕ) (hz : a (i+n) = 0) : tail a n < 1 := by
  induction i generalizing n with
  | zero =>
    rw [zero_add] at hz
    have ht : tail a (n+1) ≤ 1 := Real.ofDigits_le_one _
    have e := shift a n
    rw [hz] at e
    simp only [Fin.val_zero, Nat.cast_zero] at e
    linarith
  | succ i ih =>
    have ht := ih (n+1) (by rwa [show i+(n+1) = i+1+n by omega])
    have hb : ((a n).val : ℝ) < 2 := by exact_mod_cast (a n).isLt
    have hb' : ((a n).val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (a n).isLt
    linarith [shift a n]

theorem scaled (a : ℕ → Bit) (n : ℕ) :
    ∃ m : ℕ, Real.ofDigits a * (2:ℝ)^n = m + tail a n := by
  induction n with
  | zero => exact ⟨0, by simp [tail]⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m * 2 + (a n).val, ?_⟩
    rw [pow_succ, ← mul_assoc, hm, add_mul, shift]
    push_cast
    ring

theorem digits_of_cofinal_zero (a : ℕ → Bit)
    (hz : ∀ n, ∃ i, a (i+n) = 0) (n : ℕ) :
    Real.digits (Real.ofDigits a) 2 n = a n := by
  obtain ⟨m, hm⟩ := scaled a n
  obtain ⟨i, hi⟩ := hz (n+1)
  have hlt := tail_lt a (n+1) i hi
  have hnn : 0 ≤ tail a (n+1) := Real.ofDigits_nonneg _
  have eq : Real.ofDigits a * (2:ℝ)^(n+1) = ↑(m*2+(a n).val : ℕ) + tail a (n+1) := by
    rw [pow_succ, ← mul_assoc, hm, add_mul, shift]
    push_cast
    ring
  have fl : ⌊Real.ofDigits a * (2:ℝ)^(n+1)⌋₊ = m*2+(a n).val := by
    rw [eq, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  apply Fin.ext
  simp only [Real.digits, Nat.cast_ofNat, Fin.val_ofNat, fl]
  omega

theorem digits_number (n : ℕ) : Real.digits number 2 n = bit n :=
  digits_of_cofinal_zero bit later_zero n

theorem number_mem : number ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨i,hi⟩ := later_zero 0
  exact ⟨Real.ofDigits_nonneg _, by simpa [tail,number] using tail_lt bit 0 i hi⟩

theorem disjunctive_iff : Disjunctive number ↔
    ∀ (k : ℕ) (w : Fin k → Bit) (N : ℕ), ∃ n ≥ N,
      ∀ i : Fin k, sign (n + i.val + 1) = 1 - 2 * ((w i).val : ℝ) := by
  simp only [Disjunctive, digits_number, sign_bit, sub_right_inj, mul_right_inj'
    (show (2:ℝ) ≠ 0 by norm_num), Nat.cast_inj, Fin.val_inj]

end
end Liouville
