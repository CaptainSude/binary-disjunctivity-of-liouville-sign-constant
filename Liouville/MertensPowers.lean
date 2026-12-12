import Liouville.MertensLimit
namespace Liouville.Mertens
open Finset Residues Filter Topology
noncomputable section
open ArithmeticFunction Residues.Cyclic

def band (n : ℕ) := Ico (n+1) (n+n+1)
def extra (n : ℕ) := (band n).filter fun x => IsPrimePow x ∧ ¬ x.Prime
def weight (n : ℕ) := ∑ p ∈ intervalPrimes n, Real.log p

theorem power_unique {p i j n : ℕ} (hp : 2 ≤ p) (hi : p^i ∈ band n) (hj : p^j ∈ band n) :
    p^i = p^j := by
  have he {a b : ℕ} (ha : p^a ∈ band n) (hb : p^b ∈ band n) (hl : a < b) : False := by
    have hh : p^a*2 ≤ p^b := by
      apply (Nat.mul_le_mul_left _ hp).trans
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) hl
    obtain ⟨hx,_⟩ := mem_Ico.mp ha
    obtain ⟨_,hy⟩ := mem_Ico.mp hb
    omega
  rcases lt_trichotomy i j with h|h|h
  · exact (he hi hj h).elim
  · rw [h]
  exact (he hj hi h).elim

theorem power_bound (n : ℕ) : ∑ p ∈ extra n, vonMangoldt p ≤
    ((2*n).sqrt:ℝ) * Real.log 4 := by
  have hv (x : ℕ) (hx : x ∈ extra n) : x.minFac ∈ primes (2*n).sqrt := by
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp ha
    have hp := Nat.minFac_sq_le_self (by omega) hc
    rw [sq] at hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by omega))),
      Nat.minFac_prime (by omega)⟩
  have hin : Set.InjOn Nat.minFac (extra n : Set ℕ) := by
    intro x hx y hy e
    obtain ⟨ha,hb,_⟩ := mem_filter.mp hx
    obtain ⟨hc,hd,_⟩ := mem_filter.mp hy
    have h₁ := hb.minFac_pow_factorization_eq
    have h₂ := hd.minFac_pow_factorization_eq
    rw [← e] at h₂
    exact h₁.symm.trans ((power_unique (mem (hv x hx)).two_le (h₁.symm ▸ ha) (h₂.symm ▸ hc)).trans h₂)
  apply le_trans _ (theta _)
  calc
    _ = ∑ p ∈ (extra n).image Nat.minFac, Real.log p := by
      rw [sum_image hin]
      exact sum_congr rfl fun p hp => by rw [vonMangoldt_apply,if_pos (mem_filter.mp hp).2.1]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hv)
      (fun p hp _ => Real.log_nonneg (by exact_mod_cast (mem hp).pos))

end
end Liouville.Mertens
