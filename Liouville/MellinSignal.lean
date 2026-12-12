import Liouville.MellinRange
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

open scoped Classical
variable {J : ℕ} {s : ℝ} {Q : Finset ℕ}
def signal (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ) (X H J : ℕ) (u : ℝ)
    (s : Torus) : ℂ :=
  ∑ p ∈ Q, mode χ v p * ∑ m ∈ mids X J,
    (if sensed X H u s (p*m) then mode χ v m else 0)

theorem one_more {A B : Finset ℕ} {z : ℕ} {f : ℕ → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1)
    (h : A ⊆ B ∧ B ⊆ insert z A) :
    ‖(∑ m ∈ A, f m) - ∑ m ∈ B, f m‖ ≤ 1 := by
  rw [norm_sub_rev,← sum_sdiff_eq_sub h.1]
  have he : B \ A ⊆ {z} := by
    intro m hm
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hm
    exact mem_singleton.mpr ((mem_insert.mp (h.2 hb)).resolve_right ha)
  apply (norm_sum_le _ _).trans
  simpa using (sum_le_sum_of_subset_of_nonneg he (f := fun m => ‖f m‖)
    (fun _ _ _ => norm_nonneg _)).trans (by simpa using hf z : ∑ t ∈ ({z} : Finset ℕ), ‖f t‖ ≤ 1)

theorem signal_close (χ : DirichletCharacter ℂ q) (v : ℝ)
    (hx : x ∈ Ico X (2*X)) (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ cell X x) (hq : ∀ p ∈ Q, (J ≤ p ∧ p ≤ 2*J) ∧ 0 < p) :
    rel χ v Q X H u x ≤ ‖signal χ v Q X H J u ↑s‖ + Q.card := by
  unfold rel
  apply (norm_le_norm_sub_add _ _).trans
  rw [add_comm (‖signal _ _ _ _ _ _ _ _‖)]
  apply add_le_add _ le_rfl
  rw [bilinear,signal,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have he : ∑ _p ∈ Q, (1:ℝ) = Q.card := by simp
  apply le_trans _ he.le
  apply sum_le_sum
  intro p hp
  rw [← mul_sub,norm_mul,← sum_filter]
  have ht := squeeze hx hh hu hs (hq p hp).1 (hq p hp).2
  exact mul_le_one₀ (mode_norm χ v p) (norm_nonneg _) (one_more (mode_norm χ v) ht)

end
end Liouville.Mellin
