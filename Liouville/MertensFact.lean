import Liouville.LatticeScale
namespace Liouville.Mertens
open Finset Residues Filter Topology
noncomputable section

def primes (n : ℕ) := (range (n+1)).filter Nat.Prime
def W (n : ℕ) := ∑ p ∈ primes n, Real.log p / p
def R (n : ℕ) := ∑ p ∈ primes n, 1/(p:ℝ)
def L (n : ℕ) := Real.log n

theorem mem {p n : ℕ} (h : p ∈ primes n) : p.Prime := (mem_filter.mp h).2

theorem log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log b - Real.log a)*a ≤ b-a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne',le_sub_iff_add_le,le_div_iff₀ ha] at h
  linarith

theorem log_lo {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*L n-n ≤ Real.log (n.factorial:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [L]
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hf : 0 < (n.factorial:ℝ) := by positivity
    unfold L at *
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul (by positivity) hf.ne']
    linarith [log_ratio hp (show 0 < (n:ℝ)+1 by positivity)]

theorem log_hi (n : ℕ) : Real.log (n.factorial:ℝ) ≤ (n:ℝ)*L n := by
  have h := Real.log_le_log (show 0 < (n.factorial:ℝ) by positivity)
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rwa [Real.log_pow] at h

theorem log_fact (n : ℕ) : Real.log (n.factorial:ℝ) =
    ∑ p ∈ primes n, (n.factorial.factorization p:ℝ)*Real.log p := by
  have he : n.factorial.factorization.support = primes n := by
    change n.factorial.primeFactors = _
    ext p
    simp only [Nat.mem_primeFactors,primes,mem_filter,mem_range,Nat.lt_succ_iff]
    by_cases hp : p.Prime
    · simp [hp,hp.dvd_factorial,Nat.factorial_ne_zero]
    simp [hp]
  have h := Nat.factorization_prod_pow_eq_self (Nat.factorial_ne_zero n)
  rw [Finsupp.prod,he] at h
  have hx := congrArg (fun a : ℕ => (a:ℝ)) h
  simp only [Nat.cast_prod,Nat.cast_pow] at hx
  rw [← hx,Real.log_prod _ _ (fun p hp => pow_ne_zero _ (by exact_mod_cast (mem hp).ne_zero))]
  simp only [Real.log_pow]

end
end Liouville.Mertens
