import Liouville.SpectrumMix
namespace Liouville.Sieve
open Finset Filter Topology
noncomputable section
open scoped Classical

def whole (H : ℕ) (a b : ℝ) :=
  (pool H a b).filter fun p => ∀ q : ℕ, Nat.Prime q → Nat.log 2 q = Nat.log 2 p → q ∈ pool H a b

theorem closed_band {H : ℕ} {a b : ℝ} {Q : Finset ℕ} (h : Q ∈ menu (whole H a b)) :
    ∃ j, ∀ p : ℕ, p ∈ Q ↔ Nat.Prime p ∧ 2^j ≤ p ∧ p < 2^(j+1) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  refine ⟨Nat.log 2 x,fun p => ?_⟩
  rw [mem_filter]
  constructor
  · rintro ⟨hp,he⟩
    have hp' := (pool_mem.mp (mem_filter.mp hp).1).1
    rw [← he]
    exact ⟨hp',Nat.pow_log_le_self 2 hp'.ne_zero,Nat.lt_pow_succ_log_self (by decide) p⟩
  rintro ⟨hp,hl,hu⟩
  have he := Nat.log_eq_of_pow_le_of_lt_pow hl hu
  exact ⟨mem_filter.mpr ⟨(mem_filter.mp hx).2 p hp he,
    fun q hq eq => (mem_filter.mp hx).2 q hq (eq.trans he)⟩,he⟩

theorem double_bound {p q : ℕ} (hp : Nat.Prime p) (he : Nat.log 2 q = Nat.log 2 p) :
    (q:ℝ) ≤ 2*p := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  rw [he,pow_succ,mul_comm] at ht
  exact_mod_cast ht.le.trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hp.ne_zero))

theorem whole_mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ H : ℕ in atTop, mass (pool H (a+a) b) ≤ mass (whole H a (b+b)) := by
  filter_upwards [((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 2),((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 2),eventually_gt_atTop 0] with H h₁ h₂ hH
  change 2 ≤ (H:ℝ)^a at h₁
  change 2 ≤ (H:ℝ)^b at h₂
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p h
  obtain ⟨hp',hl,hu⟩ := pool_mem.mp h
  rw [Real.rpow_add hp] at hl
  have hh (q) (hq : Nat.Prime q) (he : Nat.log 2 q = Nat.log 2 p) : q ∈ pool H a (b+b) := by
    rw [pool_mem,Real.rpow_add hp]
    exact ⟨hq,by nlinarith [double_bound hq he.symm],by nlinarith [double_bound hp' he]⟩
  exact mem_filter.mpr ⟨hh p hp' rfl,hh⟩
end
end Liouville.Sieve
