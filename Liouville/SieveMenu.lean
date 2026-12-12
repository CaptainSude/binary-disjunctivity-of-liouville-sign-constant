import Liouville.SieveSupply
namespace Liouville.Sieve
open Finset Filter Topology Residues
noncomputable section

def pool (H : ℕ) (a b : ℝ) := primesTo ((H:ℝ)^b) \ primesTo ((H:ℝ)^a)

theorem pool_mem {H p : ℕ} {a b : ℝ} :
    p ∈ pool H a b ↔ Nat.Prime p ∧ (H:ℝ)^a < p ∧ (p:ℝ) ≤ (H:ℝ)^b := by
  rw [pool,mem_sdiff,primesTo_mem (by positivity),primesTo_mem (by positivity)]
  exact ⟨fun h => ⟨h.1.1,lt_of_not_ge (fun hu => h.2 ⟨h.1.1,hu⟩),h.1.2⟩,
    fun h => ⟨⟨h.1,h.2.2⟩,fun hu => h.2.1.not_ge hu.2⟩⟩

theorem pool_mass {a b : ℝ} (ha : 0 < a) (hab : a < b) (hm : MertensInput) :
    Tendsto (fun H : ℕ => mass (pool H a b)) atTop (𝓝 (Real.log b-Real.log a)) := by
  have hb := ha.trans hab
  obtain ⟨c,hc⟩ := hm
  have ht := ((hc.comp ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)).sub
    (hc.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop))).add_const
      (Real.log b-Real.log a)
  rw [sub_self,zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with H hH
  have hp : (1:ℝ) < H := by exact_mod_cast hH
  have hy : (0:ℝ) < H := by linarith
  have hl := Real.log_pos hp
  have hs : primesTo ((H:ℝ)^a) ⊆ primesTo ((H:ℝ)^b) := by
    intro p hh
    rw [primesTo_mem (by positivity)] at hh ⊢
    exact ⟨hh.1,hh.2.trans (Real.rpow_le_rpow_of_exponent_le hp.le hab.le)⟩
  have he : mass (pool H a b) + primeSum ((H:ℝ)^a) = primeSum ((H:ℝ)^b) := sum_sdiff hs
  dsimp only [Function.comp_apply]
  rw [Real.log_rpow hy,Real.log_rpow hy,Real.log_mul hb.ne' hl.ne',Real.log_mul ha.ne' hl.ne']
  linarith

def menu (P : Finset ℕ) :=
  (P.image (Nat.log 2)).image fun j => P.filter fun p => Nat.log 2 p = j

theorem menu_union (P : Finset ℕ) : (menu P).biUnion id = P := by
  ext p
  constructor
  · intro hp
    obtain ⟨Q,hQ,hu⟩ := mem_biUnion.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hQ
    exact (mem_filter.mp hu).1
  intro hp
  exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨Nat.log 2 p,mem_image_of_mem _ hp,rfl⟩,
    mem_filter.mpr ⟨hp,rfl⟩⟩

theorem menu_separate (P : Finset ℕ) : (menu P : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro Q hQ R hR hn
  obtain ⟨j,_,rfl⟩ := mem_image.mp hQ
  obtain ⟨k,_,rfl⟩ := mem_image.mp hR
  apply disjoint_left.mpr
  intro p hp hq
  have he : j = k := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
  exact hn (by rw [he])

theorem menu_dyadic {P : Finset ℕ} {H : ℕ} (h : ∀ p ∈ P, 0 < p ∧ p ≤ H)
    (Q : Finset ℕ) (hQ : Q ∈ menu P) :
    ∃ R : ℝ, 0 < R ∧ ∀ p ∈ Q, R ≤ p ∧ (p:ℝ) ≤ 2*R ∧ p ≤ H := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hQ
  refine ⟨2^j,by positivity,?_⟩
  intro p hp
  obtain ⟨hp',rfl⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := h p hp'
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [pow_succ,mul_comm] at hb
  exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 hl.ne',by exact_mod_cast hb.le,hu⟩

end
end Liouville.Sieve
