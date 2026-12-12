import Liouville.MellinSignal
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

open scoped Classical
variable {J : ℕ} {Q : Finset ℕ}

theorem sensed_meas (X H : ℕ) (u : ℝ) (n : ℕ) :
    MeasurableSet {s : Torus | sensed X H u s n} :=
  (compact_project 32 isCompact_Icc).measurableSet.preimage
    (measurable_id.sub_const (pos X n : Torus))

theorem signal_lp (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ) (X H J : ℕ) (u : ℝ) :
    MemLp (signal χ v Q X H J u) 2 haarAddCircle := by
  have hm : Measurable (signal χ v Q X H J u) := by
    unfold signal
    apply Finset.measurable_sum
    intro p _
    apply Measurable.mul measurable_const
    apply Finset.measurable_sum
    intro m _
    exact Measurable.ite (sensed_meas X H u (p*m)) measurable_const measurable_const
  apply MemLp.of_bound hm.aestronglyMeasurable (∑ _p ∈ Q, ∑ _m ∈ mids X J, (1:ℝ))
  filter_upwards with t
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p _
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (mode_norm χ v p)).trans
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro m _
  split
  · exact mode_norm _ _ _
  simp

theorem sampling {f : Torus → ℝ} {a : ℕ → ℝ} (hp : 0 < X)
    (hi : Integrable f haarAddCircle) (hn : ∀ t, 0 ≤ f t)
    (ha : ∀ x ∈ Ico X (2*X), 0 ≤ a x)
    (ht : ∀ x ∈ Ico X (2*X), ∀ t ∈ box X x, a x ≤ f t) :
    ∑ x ∈ Ico X (2*X), a x ≤ 256*(X:ℝ)*∫ t, f t ∂haarAddCircle := by
  have hm (i : ℕ) (_ : i ∈ Ico X (2*X)) : MeasurableSet (box X i) :=
    (compact_project 32 isCompact_Icc).measurableSet
  rw [← div_le_iff₀' (by positivity),← one_div_mul_eq_div,Finset.mul_sum]
  apply le_trans _ (setIntegral_le_integral (s := ⋃ i ∈ Ico X (2*X), box X i) hi
    (Filter.Eventually.of_forall hn))
  rw [integral_biUnion_finset _ hm (boxes X) (fun _ _ => hi.integrableOn)]
  apply sum_le_sum
  intro i h
  have he := setIntegral_mono_on (integrable_const (μ := haarAddCircle) (a i)).integrableOn
    hi.integrableOn (hm i h) (ht i h)
  rw [setIntegral_const,smul_eq_mul] at he
  exact (mul_le_mul_of_nonneg_right (box_size h) (ha i h)).trans he

theorem discrete (χ : DirichletCharacter ℂ q) (v : ℝ) (hx : 0 < X)
    (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ p ∈ Q, (J ≤ p ∧ p ≤ 2*J) ∧ 0 < p) :
    ∑ x ∈ Ico X (2*X), (rel χ v Q X H u x)^2 ≤
    512*(X:ℝ)*((∫ t, ‖signal χ v Q X H J u t‖^2 ∂haarAddCircle) + (Q.card:ℝ)^2) := by
  have he : MemLp (signal χ v Q X H J u) (↑(2:ℕ)) haarAddCircle := by
    simpa using signal_lp χ v Q X H J u
  have hi := he.integrable_norm_pow (by decide)
  have hd := (hi.const_mul 2).add (integrable_const (2*(Q.card:ℝ)^2))
  apply le_trans (sampling hx hd (fun t => by dsimp; positivity) (fun _ _ => sq_nonneg _) ?_)
  · simp only [Pi.add_apply,integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,
      integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact le_of_eq (by ring)
  intro x hx' t ht
  obtain ⟨s,hs,rfl⟩ := ht
  have hl := signal_close χ v hx' hh hu hs hq
  apply (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
  dsimp
  nlinarith [sq_nonneg (‖signal χ v Q X H J u ↑s‖ - (Q.card:ℝ))]

end
end Liouville.Mellin
