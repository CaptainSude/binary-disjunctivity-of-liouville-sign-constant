import Liouville.RigidCornerGrowth

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

open Closure
variable {x y t v : ℝ} {s q : ℕ} {E F U : ℝ → G} {a e f : Point}

omit [Group G] in
theorem norm_box {a : G} {u : ℝ} (ha : box coord u a) : ‖coord a‖ ≤ |u| :=
  (pi_norm_le_iff_of_nonneg (abs_nonneg u)).mpr (fun i => by
    rw [Real.norm_eq_abs]
    exact (ha i).trans (le_abs_self u))

omit [Group G] in
theorem box_norm {a : G} {u : ℝ} (ha : ‖coord a‖ ≤ u) : box coord u a := by
  intro i
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans ha

/-- Continuity of the group operations in global coordinates is enough. -/
theorem growth_of_coordinates (coord : G → Fin k → ℝ)
    (m : ((Fin k → ℝ) × (Fin k → ℝ)) → Fin k → ℝ)
    (i : (Fin k → ℝ) → Fin k → ℝ)
    (hm : Continuous m) (hi : Continuous i)
    (hm' : ∀ x y, m (coord x,coord y) = coord (x*y))
    (hi' : ∀ x, i (coord x) = coord x⁻¹) : Growth coord := by
  intro b
  have h := isCompact_closedBall (0 : Fin k → ℝ) |b|
  obtain ⟨v,hv⟩ := (h.prod h).exists_bound_of_continuousOn hm.continuousOn
  obtain ⟨u,hu⟩ := h.exists_bound_of_continuousOn hi.continuousOn
  have inside (a : G) (ha : box coord b a) : coord a ∈ Metric.closedBall 0 |b| := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact norm_box ha
  refine ⟨max b (max v u),le_max_left _ _,?_,?_⟩
  · intro a e ha he
    apply box_norm
    rw [← hm']
    exact (hv _ ⟨inside a ha,inside e he⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  intro a ha
  apply box_norm
  rw [← hi']
  exact (hu _ (inside a ha)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem growth_of_homeomorph [TopologicalSpace G] [IsTopologicalGroup G]
    (e : G ≃ₜ (Fin k → ℝ)) : Growth e := by
  refine growth_of_coordinates e
    (fun x => e (e.symm x.1 * e.symm x.2)) (fun x => e (e.symm x)⁻¹) ?_ ?_ ?_ ?_
  · exact e.continuous.comp
      ((e.symm.continuous.comp continuous_fst).mul (e.symm.continuous.comp continuous_snd))
  · exact e.continuous.comp e.symm.continuous.inv
  · intro x y
    simp
  intro x
  simp

end
end Liouville.Tower.Priming
