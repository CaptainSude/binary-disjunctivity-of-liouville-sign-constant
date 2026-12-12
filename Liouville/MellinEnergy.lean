import Liouville.MellinProduct
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

open Sieve Sliding Filter
def Spectral :=
  ∀ (A : Scales) (q D : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (a ε u : ℝ),
    0 < a → a < 1/4 → 0 < ε → u ∈ Set.Icc (0:ℝ) 1 →
    ∀ᶠ i in atTop, ∀ Q ∈ menu (whole (A.H i) a (1/4)),
      ∀ j : ℕ, (∀ p : ℕ, p ∈ Q ↔ Nat.Prime p ∧ 2^j ≤ p ∧ p < 2^(j+1)) →
      ∀ v : ℝ, |v| ≤ (A.X i:ℝ)^D →
      spectral χ v Q (A.X i) (A.H i) (2^j) u ≤ ε*(A.H i*mass Q)^2

theorem card_bound {k : ℕ} (hk : 0 < k) {Q : Finset ℕ}
    (hp : ∀ p ∈ Q, 0 < p ∧ (p:ℝ) ≤ (H:ℝ)/k) :
    k*(Q.card:ℝ) ≤ H*mass Q := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const,mass,mul_sum]
  apply sum_le_sum
  intro p h
  obtain ⟨ha,hb⟩ := hp p h
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mp hb

theorem Spectral.energy (h : Spectral) : Energy := by
  classical
  intro A m D hm χ a ε u ha hl he hu
  obtain ⟨k,hk⟩ := exists_nat_gt (1024/ε)
  have hd : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hn := Nat.cast_pos.mp hd
  filter_upwards [h A m D hm χ a (ε/1024) u ha hl (by positivity) hu,room_divisor A hn,
    A.large.eventually (eventually_gt_atTop 0),A.eventually_le] with i hi hr hx hh
  intro Q hQ v hv
  obtain ⟨j,hj⟩ := closed_band hQ
  have hp (p) (h : p ∈ Q) := ((hj p).mp h).1.pos
  have hb (p) (h : p ∈ Q) : (2^j ≤ p ∧ p ≤ 2*2^j) ∧ 0 < p := by
    obtain ⟨h₁,h₂,h₃⟩ := (hj p).mp h
    rw [pow_succ,mul_comm] at h₃
    exact ⟨⟨h₂,h₃.le⟩,h₁.pos⟩
  apply (discrete χ v hx hh hu hb).trans
  rw [spectral_eq χ v hx hp]
  have hc : (k:ℝ)*Q.card ≤ A.H i * mass Q := by
    apply card_bound hn
    intro p h
    have hw : p ∈ (menu (whole (A.H i) a (1/4))).biUnion id := mem_biUnion.mpr ⟨Q,hQ,h⟩
    rw [menu_union] at hw
    exact ⟨hp p h,(pool_mem.mp (mem_filter.mp hw).1).2.2.trans hr⟩
  have he' : (Q.card:ℝ)^2 ≤ ε/1024*(A.H i*mass Q)^2 := by
    have hz := (div_lt_iff₀ he).mp hk
    have hh' : 1024 ≤ ε*(k:ℝ)^2 := by
      have ho : 1 ≤ (k:ℝ) := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith) he.le]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2)
      (by positivity : 0 ≤ ε/1024))
    linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg (Q.card:ℝ))]
  apply (mul_le_mul_of_nonneg_left (add_le_add (hi Q hQ j hj v hv) he') (by positivity)).trans
  exact le_of_eq (by ring)

end
end Liouville.Mellin
