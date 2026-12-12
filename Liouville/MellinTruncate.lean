import Liouville.MellinDecay
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

theorem truncate (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ) (J : ℕ)
    (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1) {B : ℝ}
    (h : ∀ S : Finset ℤ, (∀ k ∈ S, k.natAbs ≤ X^3) →
      ∑ k ∈ S, term χ v Q X H J u k ≤ B) :
    spectral χ v Q X H J u ≤ B + 256*(X:ℝ)^2 / (X^3+1) * (Q.card:ℝ)^2 := by
  have hb (S : Finset ℤ) : ∑ k ∈ S, term χ v Q X H J u k ≤
      B + 256*(X:ℝ)^2 / (X^3+1) * (Q.card:ℝ)^2 := by
    rw [← sum_filter_add_sum_filter_not S (fun k => k.natAbs ≤ X^3)]
    apply add_le_add (h _ (fun k hk => (mem_filter.mp hk).2))
    apply (sum_le_sum (fun k _ => term_bound χ v Q J hh hu k)).trans
    rw [← mul_sum]
    have ht := series_int (S.filter fun k => ¬ k.natAbs ≤ X^3) (X^3)
      (fun k hk => le_of_not_ge (mem_filter.mp hk).2)
    apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    push_cast
    exact le_of_eq (by ring)
  exact Summable.tsum_le_of_sum_le (summable_of_sum_le (by intro k; simp only [Pi.zero_apply]; positivity) hb) hb
open Sieve Sliding Filter
def Truncated :=
  ∀ (A : Scales) (q D : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (a ε u : ℝ),
    0 < a → a < 1/4 → 0 < ε → u ∈ Set.Icc (0:ℝ) 1 →
    ∀ᶠ i in atTop, ∀ Q ∈ menu (whole (A.H i) a (1/4)),
      ∀ j : ℕ, (∀ p : ℕ, p ∈ Q ↔ Nat.Prime p ∧ 2^j ≤ p ∧ p < 2^(j+1)) →
      ∀ v : ℝ, |v| ≤ (A.X i:ℝ)^D →
      ∀ S : Finset ℤ, (∀ k ∈ S, k.natAbs ≤ A.X i^3) →
      ∑ k ∈ S, term χ v Q (A.X i) (A.H i) (2^j) u k ≤ ε*(A.H i*mass Q)^2

theorem Truncated.spectral (h : Truncated) : Spectral := by
  classical
  intro A q D hq χ a ε u ha hl he hu
  filter_upwards [h A q D hq χ a (ε/2) u ha hl (by positivity) hu,room_divisor A one_pos,
    (tendsto_natCast_atTop_atTop.comp A.large).eventually (eventually_ge_atTop (512/ε)),
    A.eventually_le] with i hi hr hx hh
  intro Q hQ j hj v hv
  apply (truncate χ v Q (2^j) hh hu (hi Q hQ j hj v hv)).trans
  have hc : (Q.card:ℝ) ≤ A.H i * mass Q := by
    simpa using card_bound one_pos (H:=A.H i) (Q:=Q) (by
      intro p hp
      have hw : p ∈ (menu (whole (A.H i) a (1/4))).biUnion id := mem_biUnion.mpr ⟨Q,hQ,hp⟩
      rw [menu_union] at hw
      exact ⟨((hj p).mp hp).1.pos,(pool_mem.mp (mem_filter.mp hw).1).2.2.trans hr⟩)
  change 512/ε ≤ (A.X i:ℝ) at hx
  have hb : 256*(A.X i:ℝ)^2 / ((A.X i:ℝ)^3+1) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hx) (sq_nonneg (A.X i:ℝ))]
  linarith only [mul_le_mul hb (pow_le_pow_left₀ (by positivity) hc 2)
    (by positivity) (by positivity)]

end
end Liouville.Mellin
