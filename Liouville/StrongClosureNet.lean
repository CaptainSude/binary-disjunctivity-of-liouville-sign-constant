import Liouville.StrongClosurePoints
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

theorem close_pair (d : ℕ) (B : ℝ) (hr : 0 < ρ) :
    ∃ K : ℕ, ∀ (J : Finset ℕ) (f : ℕ → Fin d → ℝ), K < J.card →
      (∀ a ∈ J, ∀ i, |f a i| ≤ B) →
      ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ ∀ i, |f a i - f b i| < ρ/2 := by
  classical
  let S := Set.Icc (fun _ : Fin d => -B) (fun _ : Fin d => B)
  obtain ⟨U,_,hu,hc⟩ := (isCompact_Icc : IsCompact S).finite_cover_balls
    (show 0 < ρ/4 by positivity)
  refine ⟨hu.toFinset.card,?_⟩
  intro J f hJ hb
  have hs (a : ℕ) (ha : a ∈ J) : ∃ x ∈ hu.toFinset, dist (f a) x < ρ/4 := by
    have hm : f a ∈ S :=
      ⟨fun i => (abs_le.mp (hb a ha i)).1,fun i => (abs_le.mp (hb a ha i)).2⟩
    obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hc hm)
    exact ⟨x,hu.mem_toFinset.mpr hx,h⟩
  choose! g hg h using hs
  obtain ⟨a,ha,b,hb,hab,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hJ
    (f:=g) (fun a ha => hg a ha)
  refine ⟨a,ha,b,hb,hab,fun i => ?_⟩
  have hi := h a ha
  rw [he] at hi
  have ht := dist_triangle_right (f a) (f b) (g b)
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (dist_le_pi_dist _ _ i) (by linarith [h b hb])

def Discrete (Γ : Subgroup G) (coord : G → Fin d → ℝ) (B ρ : ℝ) :=
  ∀ x y z : G, (∀ i, |coord x i| ≤ B) → (∀ i, |coord y i| ≤ B) →
    (∀ i, |coord x i - coord y i| < ρ) → z⁻¹ * (y⁻¹*x) * z ∈ Γ → x = y

structure Regular (coord : G → Fin d → ℝ) (N : ℕ) (B ρ t L : ℝ) (E : ℝ → G) : Prop where
  poly : Poly coord N E
  box : ∀ x, |x-t| ≤ L → ∀ i, |coord (E x) i| ≤ B
  slow : ∀ x, |x-t| ≤ L → ∀ i, |coord (E x) i - coord (E t) i| ≤ ρ/4

theorem conjugate {x y z u v : G} (h : x*z*u = y*z*v)
    (hu : u ∈ Γ) (hv : v ∈ Γ) : z⁻¹ * (y⁻¹*x) * z ∈ Γ := by
  have he : z⁻¹ * (y⁻¹*x) * z = v*u⁻¹ := by
    calc
      _ = z⁻¹*y⁻¹*(x*z*u)*u⁻¹ := by group
      _ = _ := by rw [h]; group
  rw [he]
  exact Γ.mul_mem hv (Γ.inv_mem hu)
end
end Liouville.Tower.Closure
