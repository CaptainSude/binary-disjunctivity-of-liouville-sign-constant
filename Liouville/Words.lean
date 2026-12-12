import Liouville.Digits
import Liouville.Return

namespace Liouville
open Filter Topology
noncomputable section

variable {k : ℕ}

def occurs (w : Fin k → Bit) (n : ℕ) : Prop := ∀ i, bit (n+i.val) = w i

/-- Harmonic frequency on the integers X+1,...,X². The digit offset is zero-based. -/
def frequency (w : Fin k → Bit) (X : ℕ) : ℝ := by
  classical
  exact (∑ n ∈ Finset.Ico X (X^2), if occurs w n then (1:ℝ)/((n:ℝ)+1) else 0) /
    (∑ n ∈ Finset.Ico X (X^2), (1:ℝ)/((n:ℝ)+1))

theorem zero_of_absent (w : Fin k → Bit) {N : ℕ}
    (h : ∀ n ≥ N, ¬ occurs w n) {X : ℕ} (hX : N ≤ X) : frequency w X = 0 := by
  unfold frequency
  rw [Finset.sum_eq_zero,zero_div]
  intro n hn
  exact if_neg (h n (hX.trans (Finset.mem_Ico.mp hn).1))

/-- Probability of the word or its complement in a product test, where p i is
the probability of matching the desired symbol at i. -/
def pairTest (p : Fin k → ℝ) : ℝ := (∏ i, p i) + ∏ i, (1 - p i)

open Classical in
def certain (p : ℝ) : ℝ := if p = 0 ∨ p = 1 then 1 else 0

theorem test_nonneg {p : Fin k → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ pairTest p :=
  add_nonneg (Finset.prod_nonneg fun i _ => (hp i).1)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2)

theorem two_certain {p : Fin k → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hz : pairTest p = 0) : 2 ≤ ∑ i, certain (p i) := by
  have h₁ : 0 ≤ ∏ i, p i := Finset.prod_nonneg fun i _ => (hp i).1
  have h₂ : 0 ≤ ∏ i, (1-p i) := Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2
  unfold pairTest at hz
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp (show (∏ i, p i) = 0 by linarith)
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp (show (∏ i, (1-p i)) = 0 by linarith)
  have hj' : p j = 1 := by linarith
  have ne : i ≠ j := by intro e; rw [e] at hi; linarith
  calc
    (2:ℝ) = ∑ t ∈ ({i,j} : Finset (Fin k)), certain (p t) := by
      rw [Finset.sum_pair ne,hi,hj']
      norm_num [certain]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intros; unfold certain; split <;> norm_num)

/-- Finite quadrature for the two scalar statistics used in the limiting bias law.
Strictly positive weights mean we list only support points. -/
structure BiasLaw (k : ℕ) where
  size : ℕ
  p : Fin size → Fin k → ℝ
  wt : Fin size → ℝ
  valid : ∀ r i, p r i ∈ Set.Icc (0:ℝ) 1
  pos : ∀ r, 0 < wt r
  total : ∑ r, wt r = 1

def BiasLaw.test (A : BiasLaw k) := ∑ r, A.wt r * pairTest (A.p r)
def BiasLaw.mass (A : BiasLaw k) := ∑ r, A.wt r * (∑ i, certain (A.p r i))

theorem BiasLaw.forcing (A : BiasLaw k) (h : A.test ≤ 0) : 2 ≤ A.mass := by
  have hn (r) (_ : r ∈ Finset.univ) : 0 ≤ A.wt r * pairTest (A.p r) :=
    mul_nonneg (A.pos r).le (test_nonneg (A.valid r))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp
    (le_antisymm h (Finset.sum_nonneg hn))
  calc
    (2:ℝ) = ∑ r, A.wt r * 2 := by rw [← Finset.sum_mul,A.total,one_mul]
    _ ≤ A.mass := by
      apply Finset.sum_le_sum
      intro r hr
      have he := (mul_eq_zero.mp (hz r hr)).resolve_left (A.pos r).ne'
      exact mul_le_mul_of_nonneg_left (two_certain (A.valid r) he) (A.pos r).le

end
end Liouville
