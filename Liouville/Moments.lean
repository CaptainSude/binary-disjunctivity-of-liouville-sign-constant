import Liouville.Words
import Mathlib.Tactic.FinCases

namespace Liouville
open Filter Topology
noncomputable section
open Classical

variable {k : ℕ}

def symbol (b : Bit) : ℝ := 1 - 2 * (b.val : ℝ)

def opposite (w : Fin k → Bit) (i : Fin k) : Bit := 1 - w i

def coeff (w : Fin k → Bit) (S : Finset (Fin k)) : ℝ :=
  ∏ i ∈ S, symbol (w i)

def total (X : ℕ) : ℝ := ∑ n ∈ Finset.Ico X (X^2), (1:ℝ)/((n:ℝ)+1)

def moment (S : Finset (Fin k)) (X : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico X (X^2), (∏ i ∈ S, sign (n+i.val+1)) / ((n:ℝ)+1)) / total X

theorem factor (a b : Bit) :
    (1 + symbol a * symbol b) / 2 = if b = a then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [symbol]

theorem coefficient_flip (w : Fin k → Bit) (S : Finset (Fin k)) :
    coeff (opposite w) S = (-1)^S.card * coeff w S := by
  have hs (a : Bit) : symbol (1-a) = (-1) * symbol a := by
    fin_cases a <;> norm_num [symbol]
  simp only [coeff, opposite, hs, Finset.prod_mul_distrib, Finset.prod_const]

theorem indicator_expansion (w : Fin k → Bit) (n : ℕ) :
    (if occurs w n then (1:ℝ) else 0) =
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        coeff w S * ∏ i ∈ S, sign (n+i.val+1)) / 2^k := by
  calc
    _ = ∏ i : Fin k, (1 + symbol (w i) * sign (n+i.val+1))/2 := by
      have hs (t : ℕ) : sign (t+1) = symbol (bit t) := sign_bit t
      simp_rw [hs, factor]
      by_cases h : occurs w n
      · rw [if_pos h]
        exact (Finset.prod_eq_one (fun i _ => if_pos (h i))).symm
      · rw [if_neg h]
        unfold occurs at h
        push_neg at h
        obtain ⟨i,hi⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_one_add]
      simp only [coeff, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]

theorem frequency_expansion (w : Fin k → Bit) (X : ℕ) :
    frequency w X =
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, coeff w S * moment S X) / 2^k := by
  have hi (n : ℕ) :
      (if occurs w n then (1:ℝ)/((n:ℝ)+1) else 0) =
      (if occurs w n then (1:ℝ) else 0)/((n:ℝ)+1) := by split <;> simp
  unfold frequency
  simp_rw [hi, indicator_expansion, Finset.sum_div]
  rw [Finset.sum_comm]
  unfold moment
  simp_rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  unfold total
  ring

/-- Tao and Teräväinen, odd-order logarithmic Chowla, on the windows (X,X²]. -/
def OddInput : Prop :=
  ∀ (k : ℕ) (S : Finset (Fin k)), Odd S.card → Tendsto (moment S) atTop (𝓝 0)

/-- Tao, logarithmically averaged two-point Chowla, on the same windows. -/
def PairInput : Prop :=
  ∀ (k : ℕ) (S : Finset (Fin k)), S.card = 2 → Tendsto (moment S) atTop (𝓝 0)

theorem complementary (odd : OddInput) (w : Fin k → Bit) :
    Tendsto (fun X => frequency w X - frequency (opposite w) X) atTop (𝓝 0) := by
  let f (S : Finset (Fin k)) (X : ℕ) :=
    (coeff w S - coeff (opposite w) S) * moment S X
  have hs (S : Finset (Fin k)) : Tendsto (f S) atTop (𝓝 0) := by
    by_cases h : Even S.card
    · simp [f, coefficient_flip, h.neg_one_pow]
    · simpa [f] using (odd k S (Nat.not_even_iff_odd.mp h)).const_mul
        (coeff w S - coeff (opposite w) S)
  have h := tendsto_finset_sum (Finset.univ : Finset (Fin k)).powerset
    (f := f) (a := fun _ => (0:ℝ)) (fun i _ => hs i)
  simp only [frequency_expansion, ← sub_div, ← Finset.sum_sub_distrib, ← sub_mul]
  simpa [f] using h.div_const ((2:ℝ)^k)

theorem total_pos {X : ℕ} (hx : 2 ≤ X) : 0 < total X := by
  apply Finset.sum_pos' (fun _ _ => by positivity)
  refine ⟨X, Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩, by positivity⟩
  nlinarith

theorem empty_limit : Tendsto (moment (∅ : Finset (Fin k))) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  simp only [moment, Finset.prod_empty]
  exact (div_self (total_pos hX).ne').symm

theorem frequency_limit (w : Fin k → Bit)
    (cancel : ∀ S : Finset (Fin k), S.Nonempty → Tendsto (moment S) atTop (𝓝 0)) :
    Tendsto (frequency w) atTop (𝓝 (1/2^k)) := by
  let f (S : Finset (Fin k)) (X : ℕ) := coeff w S * moment S X
  let lim (S : Finset (Fin k)) : ℝ := if S = ∅ then 1 else 0
  have hs (S : Finset (Fin k)) : Tendsto (f S) atTop (𝓝 (lim S)) := by
    by_cases he : S = ∅
    · subst S
      simpa [f, lim, coeff] using (empty_limit (k := k))
    · simpa [f,lim,he] using (cancel S (Finset.nonempty_iff_ne_empty.mpr he)).const_mul
        (coeff w S)
  have h := tendsto_finset_sum (Finset.univ : Finset (Fin k)).powerset
    (f := f) (a := lim) (fun i _ => hs i)
  have hlim : ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, lim S = 1 := by
    simp [lim]
  rw [hlim] at h
  have eq : frequency w = fun X =>
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, f S X) / 2^k :=
    funext (frequency_expansion w)
  rw [eq]
  exact h.div_const _

theorem short_frequency (odd : OddInput) (pair : PairInput) (hk : k ≤ 3)
    (w : Fin k → Bit) : Tendsto (frequency w) atTop (𝓝 (1/2^k)) := by
  apply frequency_limit
  intro S hS
  have h₁ := Finset.card_pos.mpr hS
  have h₂ : S.card ≤ k := by simpa using Finset.card_le_univ S
  by_cases h : S.card = 2
  · exact pair k S h
  · apply odd
    rw [← Nat.not_even_iff_odd, Nat.even_iff]
    omega

theorem all_triples (odd : OddInput) (pair : PairInput) (w : Fin 3 → Bit) (N : ℕ) :
    ∃ n ≥ N, ∀ i : Fin 3, Real.digits number 2 (n+i.val) = w i := by
  simp only [digits_number]
  change ∃ n ≥ N, occurs w n
  by_contra! h
  have hz : frequency w =ᶠ[atTop] fun _ => (0:ℝ) := by
    filter_upwards [eventually_ge_atTop N] with X hx
    exact zero_of_absent w h hx
  have he := tendsto_nhds_unique (short_frequency odd pair le_rfl w)
    (tendsto_const_nhds.congr' hz.symm)
  norm_num at he

end
end Liouville
