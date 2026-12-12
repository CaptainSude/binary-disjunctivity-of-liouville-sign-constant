import Liouville.BandSize
import Mathlib.NumberTheory.SumPrimeReciprocals
namespace Liouville.Residues
open Finset
noncomputable section

theorem trim_band (s : Finset ℕ) (hl : ∀ p ∈ s, 4 ≤ p)
    (hs : 1/2 ≤ ∑ p ∈ s, 1/(p:ℝ)) :
    ∃ t ⊆ s, (∑ p ∈ t, 1/(p:ℝ)) ∈ Set.Icc (1/2:ℝ) (3/4) := by
  induction s using Finset.induction_on with
  | empty => norm_num at hs
  | @insert a s ha ih =>
    by_cases hh : 1/2 ≤ ∑ p ∈ s, 1/(p:ℝ)
    · obtain ⟨t,ht,h⟩ := ih (fun p hp => hl p (mem_insert_of_mem hp)) hh
      exact ⟨t,ht.trans (subset_insert _ _),h⟩
    refine ⟨_,Subset.rfl,hs,?_⟩
    have h : (4:ℝ) ≤ a := by exact_mod_cast hl a (mem_insert_self _ _)
    rw [sum_insert ha]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) h]

theorem prime_band {B j : ℕ} (hb : 2 ≤ B) (hj : 4*j ≤ B) :
    ∃ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) ∧ BandSize (fun i : t => i.val) B j := by
  let s := (4 ^ ((B^3).primesBelow.card + 1) : ℕ).succ.primesBelow \ (B^3).primesBelow
  have spec (p : ℕ) (hp : p ∈ s) : Nat.Prime p ∧ B^3 ≤ p := by
    obtain ⟨hu,hl⟩ := mem_sdiff.mp hp
    have h := Nat.prime_of_mem_primesBelow hu
    exact ⟨h,by simpa [Nat.primesBelow,h] using hl⟩
  have hl (p : ℕ) (hp : p ∈ s) : 4 ≤ p :=
    le_trans (by decide : 4 ≤ 2^3) ((Nat.pow_le_pow_left hb 3).trans (spec p hp).2)
  obtain ⟨t,ht,lo,hi⟩ := trim_band s hl (one_half_le_sum_primes_ge_one_div (B^3))
  refine ⟨t,fun p hp => (spec p (ht hp)).1,hb,hj,fun i => (spec _ (ht i.property)).2,?_,?_⟩
  · change _ ≤ ∑ i ∈ t.attach, 1/(i.val:ℝ)
    rwa [Finset.sum_attach t (fun p => 1/(p:ℝ))]
  · change (∑ i ∈ t.attach, 1/(i.val:ℝ)) ≤ _
    rwa [Finset.sum_attach t (fun p => 1/(p:ℝ))]

end
end Liouville.Residues
