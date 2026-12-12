import Liouville.TwistRange
namespace Liouville.Explicit
open Finset Filter Topology Spectrum
noncomputable section
open ArithmeticFunction

def integers (x : ℝ) := (range (⌊x⌋₊+1)).filter fun n : ℕ => (n:ℝ) < x
def higher (x : ℝ) := (integers x).filter fun n => IsPrimePow n ∧ ¬ n.Prime

theorem fibre {x : ℝ} (hx : 1 ≤ x) {p : ℕ} (hp : 0 < p) :
    ∑ n ∈ higher x with n.minFac = p, vonMangoldt n ≤ Real.log x := by
  let s := (higher x).filter fun n => n.minFac = p
  have data (n : ℕ) (h : n ∈ s) :
      p^(n.factorization p) = n ∧ 1 < n ∧ n ≤ ⌊x⌋₊ ∧ vonMangoldt n = Real.log p := by
    obtain ⟨hh,rfl⟩ := mem_filter.mp h
    obtain ⟨hi,hq,_⟩ := mem_filter.mp hh
    exact ⟨hq.minFac_pow_factorization_eq,hq.one_lt,Nat.le_of_lt_succ
      (mem_range.mp (mem_filter.mp hi).1),by rw [vonMangoldt_apply,if_pos hq]⟩
  by_cases hs : s.Nonempty
  · obtain ⟨n,hn⟩ := hs
    have h₂ : 1 < p := by
      rw [← (mem_filter.mp hn).2]
      exact (Nat.minFac_prime (data n hn).2.1.ne').one_lt
    have hc : s.card ≤ (Ioc 0 (Nat.log p ⌊x⌋₊)).card := by
      apply card_le_card_of_injOn (fun n => n.factorization p)
      · intro i hi
        obtain ⟨he,hl,hu,_⟩ := data i hi
        apply mem_Ioc.mpr
        refine ⟨Nat.pos_of_ne_zero (fun hz => ?_),Nat.le_log_of_pow_le h₂ (he.le.trans hu)⟩
        change i.factorization p = 0 at hz
        rw [hz,pow_zero] at he
        exact hl.ne he
      intro i hi j hj e
      exact (data i hi).1.symm.trans ((congrArg (p ^ ·) e).trans (data j hj).1)
    rw [Nat.card_Ioc,Nat.sub_zero] at hc
    have hl : 0 < (p:ℝ) := by exact_mod_cast hp
    have he : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
    have hu : (p:ℝ)^s.card ≤ x := by
      apply le_trans _ (Nat.floor_le (by linarith : 0 ≤ x))
      exact_mod_cast (Nat.pow_le_pow_right hp hc).trans (Nat.pow_log_le_self p he.ne')
    have hh := Real.log_le_log (by positivity) hu
    rw [Real.log_pow] at hh
    change ∑ n ∈ s, vonMangoldt n ≤ _
    rw [sum_congr rfl (fun i hi => (data i hi).2.2.2),sum_const,nsmul_eq_mul]
    exact hh
  change ∑ n ∈ s, vonMangoldt n ≤ _
  simpa [not_nonempty_iff_eq_empty.mp hs] using Real.log_nonneg hx

theorem higher_bound {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ higher x, vonMangoldt n ≤ Real.sqrt x * Real.log x := by
  have hm (n) (hn : n ∈ higher x) : n.minFac ∈ Ioc 0 ⌊x⌋₊.sqrt := by
    obtain ⟨hi,hq,hp⟩ := mem_filter.mp hn
    have he := Nat.minFac_sq_le_self (show 0 < n from Nat.zero_lt_one.trans hq.one_lt) hp
    rw [sq] at he
    exact mem_Ioc.mpr ⟨Nat.minFac_pos n,Nat.le_sqrt.mpr
      (he.trans (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)))⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply (sum_le_sum (fun p hp => fibre hx (mem_Ioc.mp hp).1)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx)
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (Nat.floor_le (by linarith : 0 ≤ x))
  rw [sq]
  exact_mod_cast Nat.sqrt_le _

end
end Liouville.Explicit
