import Liouville.Characters
namespace Liouville.Subgrid
open Finset
noncomputable section

abbrev Multi (k d : ℕ) := Fin k → Fin (d+1)
variable {k d : ℕ}

def deg (a : Multi k d) := ∑ i, (a i).val
abbrev Index (k d : ℕ) := {a : Multi k d // 1 ≤ deg a}
def order (a : Index k d) := deg a.val

def monomial (a : Multi k d) (z : Fin k → ℝ) := ∏ i, z i ^ (a i).val

def factor (b : ℤ) (a m : ℕ) : ℤ := m.choose a * b^(m-a)
def entry (b : Fin k → ℤ) (a m : Multi k d) := ∏ i, factor (b i) (a i).val (m i).val

theorem choose_bound (m a : ℕ) : (m.choose a:ℝ) ≤ 2^m := by
  by_cases h : m < a
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero]; positivity
  have he := add_pow (1:ℝ) 1 m
  simp only [one_pow,one_mul,one_add_one_eq_two] at he
  rw [he]
  exact single_le_sum (fun i _ => Nat.cast_nonneg _) (mem_range.mpr (by omega))

theorem binomial (q z : ℝ) (b : ℤ) (m : Fin (d+1)) :
    (q*z+b)^m.val = ∑ a : Fin (d+1),
      q^a.val * z^a.val * (factor b a.val m.val:ℝ) := by
  rw [add_pow,Fin.sum_univ_eq_sum_range (fun a => q^a * z^a * (factor b a m.val:ℝ))]
  refine Eq.trans ?_ (sum_subset (s₁ := range (m.val+1)) (range_mono (by omega)) ?_)
  · apply sum_congr rfl
    intro i _
    unfold factor
    push_cast
    rw [mul_pow]
    ring
  · intro i _ hi
    simp only [mem_range] at hi
    simp [factor,Nat.choose_eq_zero_of_lt (by omega : m.val < i)]

theorem expand_monomial (q : ℝ) (b : Fin k → ℤ) (z : Fin k → ℝ) (m : Multi k d) :
    monomial m (fun i => q*z i + b i) =
      ∑ a : Multi k d, q^deg a * monomial a z * (entry b a m:ℝ) := by
  unfold monomial
  simp_rw [binomial]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum]
  simp only [entry,Int.cast_prod,deg]

def poly (x : Index k d → ℝ) (z : Fin k → ℝ) :=
  ∑ m, x m * monomial m.val z

def coefficient (x : Index k d → ℝ) (q : ℕ) (b : Fin k → ℤ) (a : Multi k d) :=
  (q:ℝ)^deg a * ∑ m, (entry b a m.val:ℝ) * x m

theorem expansion (x : Index k d → ℝ) (q : ℕ) (b : Fin k → ℤ) (z : Fin k → ℝ) :
    poly x (fun i => q*z i + b i) =
      ∑ a : Multi k d, coefficient x q b a * monomial a z := by
  unfold poly coefficient
  simp_rw [expand_monomial,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro m _
  ring

theorem degree_le (a : Multi k d) : deg a ≤ k*d := by
  simpa [deg] using sum_le_sum (s := univ)
    (fun i _ => show (a i).val ≤ d from Nat.lt_succ_iff.mp (a i).isLt)

theorem below {b : Fin k → ℤ} {a m : Multi k d} (hne : entry b a m ≠ 0) :
    ∀ i, (a i).val ≤ (m i).val := by
  intro i
  by_contra! h
  exact hne (prod_eq_zero (mem_univ i) (by simp [factor,Nat.choose_eq_zero_of_lt h]))

theorem strict {b : Fin k → ℤ} {a m : Index k d} (hne : entry b a.val m.val ≠ 0)
    (ne : m ≠ a) : order a < order m := by
  have h := below hne
  apply sum_lt_sum (s := univ) (fun i _ => h i)
  by_contra! hn
  apply ne
  exact Subtype.ext (funext fun i => Fin.ext (le_antisymm (hn i (mem_univ _)) (h i)))

def translation (b : Fin k → ℤ) (a : Index k d) : Row order a where
  support := univ.filter fun m => order a < order m
  higher := fun _ h => (mem_filter.mp h).2
  entry := fun m => entry b a.val m.val

theorem diagonal (b : Fin k → ℤ) (a : Multi k d) : entry b a a = 1 := by
  simp [entry,factor]

theorem row_identity (x : Index k d → ℝ) (q : ℕ) (b : Fin k → ℤ) (a : Index k d) :
    coefficient x q b a.val = (q:ℝ)^order a * (translation b a).value x := by
  unfold coefficient Row.value
  congr 1
  rw [← add_sum_erase _ _ (mem_univ a), diagonal,Int.cast_one,one_mul]
  congr 1
  symm
  apply sum_subset
  · intro m hm
    have h : order a < order m := (mem_filter.mp hm).2
    exact mem_erase.mpr ⟨fun e => (ne_of_lt h) (congrArg order e.symm),mem_univ _⟩
  · intro m hm h
    have hz : entry b a.val m.val = 0 := by
      by_contra he
      exact h (mem_filter.mpr ⟨mem_univ _,strict he (mem_erase.mp hm).1⟩)
    simp [translation,hz]

theorem entry_bound {N : ℝ} (hn : 0 < N) (b : Fin k → ℤ)
    (hb : ∀ i, |(b i:ℝ)| ≤ N) (a m : Multi k d) :
    |(entry b a m:ℝ)| * N^deg a ≤ (2:ℝ)^(k*d) * N^deg m := by
  by_cases he : entry b a m = 0
  · rw [he,Int.cast_zero,abs_zero,zero_mul]; positivity
  have h := below he
  have hc (i : Fin k) : |(factor (b i) (a i).val (m i).val:ℝ)| * N^(a i).val ≤
      2^(m i).val * N^(m i).val := by
    unfold factor
    push_cast
    rw [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
    refine mul_le_mul (choose_bound _ _) ?_ (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb i) _)
      (pow_nonneg hn.le _)).trans (by rw [← pow_add,Nat.sub_add_cancel (h i)])
  have ht := prod_le_prod (s := univ) (fun i _ => by positivity) (fun i _ => hc i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,← abs_prod] at ht
  unfold entry
  rw [Int.cast_prod]
  exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) (degree_le m)) (by positivity))

def scale (k d : ℕ) : ℝ :=
  1 + (Fintype.card (Index k d):ℝ) * 2^(k*d)

def OnGrid (x : Index k d → ℝ) (q : ℕ) (N L : ℝ) :=
  ∃ b : Fin k → ℤ, (∀ i, |(b i:ℝ)| ≤ N) ∧
    ∀ a : Index k d, Near (coefficient x q b a.val)
      ((q:ℝ)^order a * (L/N^order a))

theorem OnGrid.bounds {x : Index k d → ℝ} {q : ℕ} {N L : ℝ}
    (hn : 0 < N) (h : OnGrid x q N L) :
    ∃ A : ∀ i, Row order i, Bounds (k*d) (Fintype.card (Index k d)) N L
      (2^(k*d)) order q A x := by
  obtain ⟨b,hb,hc⟩ := h
  refine ⟨translation b,fun i => degree_le i.val,
    fun _ => card_le_univ _,fun i j _ => entry_bound hn b hb i.val j.val,?_⟩
  intro i
  simpa only [row_identity] using hc i

theorem polynomial_character {H : Type} [Fintype H] {Y : ℕ} {N L : ℝ}
    (hn : 0 < N) (hl : 1 ≤ L) (large : 2*L*(scale k d)^(k*d)*(Y:ℝ)^2 < N)
    (bad : Finset ℕ) (prime : ∀ p ∈ bad, Nat.Prime p) (size : ∀ p ∈ bad, p ≤ Y)
    (x : H → Index k d → ℝ)
    (witness : ∀ p ∈ bad, ∃ h : H, OnGrid (x h) p N L)
    (many : Fintype.card H < bad.card) :
    ∃ h : H, ∀ i, Near (x h i) (radius (k*d) N L (scale k d) order i) := by
  unfold scale at *
  apply common_character hn hl (by positivity) (fun i => i.property) large bad prime size x _ many
  intro p hp
  obtain ⟨h,hh⟩ := witness p hp
  exact ⟨h,hh.bounds hn⟩
end
end Liouville.Subgrid
