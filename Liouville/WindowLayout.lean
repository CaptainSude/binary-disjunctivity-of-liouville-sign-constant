import Liouville.GridBridge
namespace Liouville.Fit
open Finset Residues
noncomputable section

structure Layout (x : ℕ) where
  large : 2 ≤ x
  J : Type
  [fj : Fintype J]
  block : J → Finset ℕ
  inside : ∀ j, block j ⊆ Ico x (x^2)
  disjoint : Set.PairwiseDisjoint (↑(univ : Finset J)) block
  last : J → ℕ
  upper : ∀ j, ∀ i ∈ block j, i ≤ last j
  width : ℕ
  span : ∀ j, ∀ i ∈ block j, last j ≤ i + width

attribute [local instance] Layout.fj
namespace Layout
variable {x : ℕ} (L : Layout x)

def sites := univ.biUnion L.block
def weight (j : L.J) := 1/((L.last j:ℝ)+1)
def μ (j : L.J) := L.weight j * (L.block j).card / mass x (x^2)
def avg (j : L.J) (f : Row) :=
  (∑ i ∈ L.block j, f (i+1))/(L.block j).card

include L in
theorem positive : 0 < mass x (x^2) := by
  linarith [harm_lower L.large]

theorem subset : L.sites ⊆ Ico x (x^2) := by
  intro i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact L.inside j hj

theorem pos (j : L.J) : 0 ≤ L.μ j := by
  have := L.positive
  unfold μ weight
  positivity

theorem weighted (j : L.J) (f : Row) :
    L.μ j * L.avg j f = (∑ i ∈ L.block j, L.weight j*f (i+1))/mass x (x^2) := by
  by_cases h : L.block j = ∅
  · simp [μ,avg,h]
  have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have := L.positive
  unfold μ avg
  rw [← mul_sum]
  field_simp

theorem lower (j : L.J) (i : ℕ) (hi : i ∈ L.block j) :
    L.weight j ≤ 1/((i:ℝ)+1) :=
  one_div_le_one_div_of_le (by positivity) (by gcongr; exact L.upper j i hi)

theorem dominated (f : Row) (hf : ∀ t, 0 ≤ f t) :
    ∑ j, L.μ j * L.avg j f ≤ meanOn x f := by
  simp_rw [L.weighted]
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ L.positive.le
  apply le_trans (b := ∑ i ∈ L.sites, 1/((i:ℝ)+1)*f (i+1))
  · rw [sites,sum_biUnion L.disjoint]
    exact sum_le_sum fun j _ => sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (L.lower j i hi) (hf _)
  exact sum_le_sum_of_subset_of_nonneg L.subset fun _ _ _ => mul_nonneg (by positivity) (hf _)

theorem total : ∑ j, L.μ j ≤ 1 := by
  have h := L.dominated (fun _ => 1) (fun _ => zero_le_one)
  rw [mean_const L.positive] at h
  apply le_trans _ h
  apply sum_le_sum
  intro j _
  by_cases e : L.block j = ∅
  · simp [μ,e]
  have hp : (0:ℝ) < (L.block j).card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  simp [avg,hp.ne']

end Layout
end
end Liouville.Fit
