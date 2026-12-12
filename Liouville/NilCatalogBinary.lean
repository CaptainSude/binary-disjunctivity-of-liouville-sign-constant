import Liouville.NilCatalogFamily
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

namespace Family
variable (D : Family)
theorem binary (a b : ℕ) (R : ℝ) (hr : 0 ≤ R) :
    ∃ e, ∀ F : ℝ → ℝ → ℝ, (∀ x y, |F x y| ≤ 1) →
      (∀ x y z w, |F x y-F z w| ≤ R*(|x-z|+|y-w|)) →
      ∀ f ∈ D.rows a, ∀ g ∈ D.rows b, (fun t => F (f t) (g t)) ∈ D.rows e := by
  obtain ⟨e,h⟩ := D.compose (max a b) 2 R hr
  refine ⟨e,?_⟩
  intro F hf hl f ha g hb
  have hc : Contract R (fun x : Fin 2 → ℝ => F (x 0) (x 1)) := by
    refine ⟨fun _ => hf _ _,fun x y => ?_⟩
    simpa [gap,Fin.sum_univ_two] using hl (x 0) (x 1) (y 0) (y 1)
  let u := fun i : Fin 2 => if i = 0 then f else g
  have hu (i) : u i ∈ D.rows (max a b) := by
    unfold u
    split
    · exact D.nested _ _ (le_max_left _ _) ha
    exact D.nested _ _ (le_max_right _ _) hb
  simpa [u] using h _ hc u hu

theorem combine (c d : ℕ) (η : ℝ) :
    ∃ e, ∀ f ∈ D.rows d, ∀ g ∈ D.rows c, ∀ s, |s| = η → update s f g ∈ D.rows e := by
  obtain ⟨e,he⟩ := D.binary d c (1+|η|) (by positivity)
  refine ⟨e,?_⟩
  intro f hf g hg s hs
  apply he (fun x y => unitClip (x+s*y)) (fun _ _ => clip_bound _) _ f hf g hg
  intro x y z w
  apply (clip_lip _ _).trans
  rw [show x+s*y-(z+s*w) = x-z+s*(y-w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,← hs,abs_abs]
  nlinarith [abs_nonneg (y-w),mul_nonneg (abs_nonneg s) (abs_nonneg (x-z))]

theorem product (c d : ℕ) :
    ∃ e, ∀ f ∈ D.rows c, ∀ g ∈ D.rows d, f*g ∈ D.rows e := by
  obtain ⟨e,he⟩ := D.binary c d 1 zero_le_one
  refine ⟨e,?_⟩
  intro f hf g hg
  have ht := he (fun x y => unitClip x * unitClip y) (by
    intro x y
    rw [abs_mul]
    exact mul_le_one₀ (clip_bound _) (abs_nonneg _) (clip_bound _)) (by
      intro x y z w
      rw [one_mul,show unitClip x*unitClip y-unitClip z*unitClip w =
        (unitClip x-unitClip z)*unitClip y + unitClip z*(unitClip y-unitClip w) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (clip_bound y)).trans (clip_lip _ _))
        ((mul_le_of_le_one_left (abs_nonneg _) (clip_bound z)).trans (clip_lip _ _))) f hf g hg
  change (fun i => f i*g i) ∈ _
  simpa only [clip_fixed (D.bound hf _),clip_fixed (D.bound hg _)] using ht
end Family
end
end Liouville.NilCatalog
