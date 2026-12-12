import Liouville.StrongClosureBounds
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

open Liouville.Collision (cost cost_nonneg)
variable {R' : ℝ}

def radius (R : ℝ) (N : ℕ) := (2*R)^2*(N+1)

def limit (N : ℕ) (B ρ : ℝ) :=
  max 1 (max (8*((N:ℝ)+1)^2) (32*cost 1 (1+N) N B*((N:ℝ)+1)^2/ρ))

theorem separation (hr : 0 < ρ) (hp : limit N B ρ ≤ R')
    (hl : R'^10 ≤ L) :
    radius R' N ≤ L / (2*R'*((N:ℝ)+1)) ∧
    cost 1 (1+N) N B * (radius R' N / (L / (2*R'*((N:ℝ)+1)))) ≤ ρ/4 := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp hp
  obtain ⟨hc,hd⟩ := max_le_iff.mp hb
  have hr' : 0 < R' := by linarith
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hu := (pow_le_pow_right₀ ha (by decide : 4 ≤ 10)).trans hl
  unfold radius
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ R'^3 by positivity),hu]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp hd)
    (show 0 ≤ R'^3 by positivity),mul_le_mul_of_nonneg_right hu hr.le]

omit [Group G] in
theorem Poly.at_scale (hp : Poly coord N E) (hr : 0 < ρ) (hB : 0 ≤ B)
    (hR : limit N B ρ ≤ R') (hl : R'^10 ≤ L)
    (hb : ∀ y, |y-t| ≤ L/(2*R') → ∀ i, |coord (E y) i| ≤ B) :
    Regular coord N B ρ t (radius R' N) E := by
  have h₁ : 1 ≤ R' := (max_le_iff.mp hR).1
  have h₂ : 0 < R' := by linarith
  have h₃ : 0 < L := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hh,hs⟩ := separation hr hR hl
  apply hp.regular (by positivity) hB _ hh hs
  intro y hy
  rw [← div_div,div_mul_cancel₀ _ (by positivity)] at hy
  exact hb y hy
end
end Liouville.Tower.Closure
