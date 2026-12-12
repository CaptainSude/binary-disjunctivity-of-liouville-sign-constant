import Liouville.SieveMultiples
namespace Liouville.Sieve
open Finset
noncomputable section

def mass (P : Finset ℕ) := ∑ p ∈ P, 1/(p:ℝ)
def weight (P : Finset ℕ) (t : ℕ) := ∑ p ∈ P, mark p t

variable {P : Finset ℕ}

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity

theorem first_lower (h : ∀ p ∈ P, Nat.Prime p) (Z : ℕ) :
    Z*mass P-P.card ≤ ∑ t ∈ Ioc 0 Z, weight P t := by
  unfold weight mass
  rw [sum_comm,mul_sum]
  have ht := sum_le_sum (s := P) fun p hp => floor_lower (h p hp).pos Z
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht.trans (le_of_eq (sum_congr rfl fun p hp => (multiples (h p hp).pos Z).symm))

theorem joint {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (Z : ℕ) :
    ∑ t ∈ Ioc 0 Z, mark p t * mark q t ≤
      Z*(1/(p:ℝ))*(1/(q:ℝ)) + if p = q then Z*(1/(p:ℝ)) else 0 := by
  by_cases he : p = q
  · subst q
    have ht (t) : mark p t * mark p t = mark p t := by unfold mark; split <;> simp
    simp only [if_true,ht]
    rw [multiples hp.pos]
    exact (floor_upper hp.pos Z).trans (le_add_of_nonneg_left (by positivity))
  have hc := (Nat.coprime_primes hp hq).mpr he
  have ht (t) : mark p t*mark q t = mark (p*q) t := by
    unfold mark
    have hd : p*q ∣ t ↔ p ∣ t ∧ q ∣ t :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [hd]
    by_cases a : p ∣ t <;> by_cases b : q ∣ t <;> simp [a,b]
  simp only [ht,if_neg he,add_zero]
  have hpos := Nat.mul_pos hp.pos hq.pos
  rw [multiples hpos]
  apply (floor_upper hpos Z).trans
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

theorem second_upper (h : ∀ p ∈ P, Nat.Prime p) (Z : ℕ) :
    ∑ t ∈ Ioc 0 Z, (weight P t)^2 ≤ Z*mass P*mass P+Z*mass P := by
  simp only [weight,sq,sum_mul_sum]
  rw [sum_comm]
  unfold mass
  rw [mul_sum (a := (Z:ℝ)),sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [sum_comm]
  have ht := sum_le_sum (s := P) fun q hq => joint (h p hp) (h q hq) Z
  rw [sum_add_distrib,← mul_sum,sum_ite_eq,if_pos hp] at ht
  exact ht

theorem variance (h : ∀ p ∈ P, Nat.Prime p) (Z : ℕ) :
    ∑ t ∈ Ioc 0 Z, (weight P t-mass P)^2 ≤ (Z+2*(P.card:ℝ))*mass P := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  linarith only [second_upper h Z,mul_le_mul_of_nonneg_right (first_lower h Z) (mass_nonneg P)]

theorem deviation (h : ∀ p ∈ P, Nat.Prime p) (Z : ℕ) :
    (∑ t ∈ Ioc 0 Z, |weight P t-mass P|)^2 ≤ Z*((Z+2*(P.card:ℝ))*mass P) := by
  have hu := sum_mul_sq_le_sq_mul_sq (Ioc 0 Z) (fun _ => (1:ℝ)) (fun t => |weight P t-mass P|)
  simp only [one_mul,one_pow,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,
    mul_one,sq_abs] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (variance h Z) (by positivity))

end
end Liouville.Sieve
