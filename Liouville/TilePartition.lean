import Liouville.Retention
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section

abbrev Tests := List (ℕ → Bool)
def key (s : Tests) (i : ℕ) := s.map (fun b => b i)
def fiber (T : ℕ) (s : Tests) (v : List Bool) :=
  (range T).filter (fun i => key s i = v)
def cellMean (T : ℕ) (s : Tests) (A : ℕ → ℝ) (v : List Bool) :=
  (∑ i ∈ fiber T s v, A i) / (fiber T s v).card
def project (T : ℕ) (s : Tests) (A : ℕ → ℝ) (i : ℕ) :=
  cellMean T s A (key s i)

def errorSum (T : ℕ) (A F : ℕ → ℝ) := ∑ i ∈ range T, (A i - F i)^2
def respects (s : Tests) (F : ℕ → ℝ) := ∀ i j, key s i = key s j → F i = F j

variable {A F : ℕ → ℝ} {s : Tests} {T : ℕ}

theorem project_unit (ha : ∀ i, A i ∈ Set.Icc (0:ℝ) 1) (T : ℕ) (s : Tests) (i : ℕ) :
    project T s A i ∈ Set.Icc (0:ℝ) 1 := by
  unfold project cellMean
  refine ⟨div_nonneg (sum_nonneg fun j _ => (ha j).1) (by positivity),?_⟩
  by_cases h : (fiber T s (key s i)).card = 0
  · simp [h]
  apply (div_le_iff₀ (by positivity : 0 < ((fiber T s (key s i)).card:ℝ))).mpr
  simpa using sum_le_sum (s := fiber T s (key s i)) fun j _ => (ha j).2

theorem project_respects (T : ℕ) (s : Tests) (A : ℕ → ℝ) : respects s (project T s A) :=
  fun _ _ e => congrArg (cellMean T s A) e

theorem project_orthogonal (T : ℕ) (A : ℕ → ℝ) (hf : respects s F) :
    ∑ i ∈ range T, F i * (A i-project T s A i) = 0 := by
  have h : ∀ i ∈ range T, key s i ∈ (range T).image (key s) := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_eq_zero
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  let V := fiber T s (key s a)
  have hp : 0 < V.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have e : ∑ i ∈ V, F i * (A i-project T s A i) =
      ∑ i ∈ V, F a * (A i-cellMean T s A (key s a)) := by
    apply sum_congr rfl
    intro i hi
    have he := (mem_filter.mp hi).2
    rw [hf i a he,project,he]
  change ∑ i ∈ V, F i * (A i-project T s A i) = 0
  rw [e,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  change F a * ((∑ i ∈ V, A i) - V.card*((∑ i ∈ V, A i)/V.card)) = 0
  rw [mul_div_cancel₀ _ (by positivity),sub_self,mul_zero]

theorem project_best (T : ℕ) (A : ℕ → ℝ) (hf : respects s F) :
    errorSum T A (project T s A) ≤ errorSum T A F := by
  let G := project T s A
  have hr : respects s (fun i => G i - F i) := fun i j e =>
    congrArg₂ (· - ·) (project_respects T s A i j e) (hf i j e)
  have hz := project_orthogonal T A hr
  have h (i : ℕ) (_ : i ∈ range T) :
      (A i-G i)^2 + 2*((G i-F i)*(A i-G i)) ≤ (A i-F i)^2 := by
    nlinarith [sq_nonneg (G i-F i)]
  have hh := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,hz,mul_zero,add_zero] at hh
  exact hh

theorem project_error (ha : ∀ i, A i ∈ Set.Icc (0:ℝ) 1) (T : ℕ) (s : Tests) :
    errorSum T A (project T s A) ≤ T := by
  refine (project_best T A (F := fun _ => 0) (s := s) (fun _ _ _ => rfl)).trans ?_
  have h (i : ℕ) (_ : i ∈ range T) : (A i-0)^2 ≤ 1 := by
    nlinarith [(ha i).1,(ha i).2]
  simpa [errorSum] using sum_le_sum h

end
end Liouville.Residues.Cyclic
