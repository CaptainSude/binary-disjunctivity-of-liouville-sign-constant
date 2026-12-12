import Liouville.MertensPowers
namespace Liouville.Mertens
open Finset Residues Filter Topology
noncomputable section
open ArithmeticFunction Residues.Cyclic

def T (n : ℕ) := ∑ p ∈ primes n, Real.log p
def PNT := Tendsto (fun n : ℕ => T n / (n:ℝ)) atTop (𝓝 1)

theorem split_weight (n : ℕ) : T (2*n) = T n + weight n := by
  have he : primes (2*n) = primes n ∪ intervalPrimes n := by
    ext p
    simp only [primes,mem_filter,mem_range,mem_union,in_interval]
    by_cases h : p.Prime <;> simp [h]; omega
  have hd : Disjoint (primes n) (intervalPrimes n) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hl := mem_range.mp (mem_filter.mp hp).1
    have hu := (in_interval.mp hq).1.1
    omega
  rw [T,he,sum_union hd]; rfl

theorem band_weight (h : PNT) : Tendsto (fun n : ℕ => weight n / (n:ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  unfold PNT at h
  have he := ((h.comp ht).const_mul 2).sub h
  rw [show (2:ℝ)*1-1 = 1 by norm_num] at he
  apply he.congr
  intro n
  simp only [Function.comp_apply,split_weight,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem mangoldt_eq (n : ℕ) : (∑ q ∈ range n, mangoldt n q) =
    weight n / n + (∑ p ∈ extra n, vonMangoldt p) / n := by
  have he : (∑ p ∈ band n, vonMangoldt p) = weight n + ∑ p ∈ extra n, vonMangoldt p := by
    rw [← sum_filter_add_sum_filter_not _ Nat.Prime]
    congr 1
    · exact sum_congr rfl fun p hp => vonMangoldt_apply_prime (mem_filter.mp hp).2
    have hs : extra n ⊆ (band n).filter (fun p => ¬ p.Prime) := by
      intro p h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
    symm
    apply sum_subset hs
    intro p hp h
    exact vonMangoldt_eq_zero_iff.mpr fun hh =>
      h (mem_filter.mpr ⟨(mem_filter.mp hp).1,hh,(mem_filter.mp hp).2⟩)
  rw [band,sum_Ico_eq_sum_range,show n+n+1-(n+1) = n by omega] at he
  simp only [mangoldt,← sum_div,he,add_div]

end
end Liouville.Mertens
