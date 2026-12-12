import Liouville.StrongClosurePackBounds
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

open Replicate ClusterPack
open scoped Classical
variable {I : Type} {D : Network ℝ I G} {U : State D P Γ}
  {Pr : Finset ℕ} {k K H Y₀ : ℕ} {R' C B₀ : ℝ}
  {A T : Point → Point → Prop} {x y z : Point}
variable {J l : ℕ}

/-- A single net at the largest coordinate bound suffices for all stages.
The size can depend on the bound and dimension but not on the lattice index. -/
theorem TwoStep.supplies (h : TwoStep Γ coord ρ)
    (inj : Function.Injective coord) (hr : 0 < ρ) (B : ℝ) :
    ∃ l : ℕ, Discrete Γ coord B ρ ∧ Threshold d B ρ l := by
  obtain ⟨l,hl⟩ := threshold_exists d B hr
  exact ⟨l,h.discrete inj B,hl⟩

theorem Ladder.supplies (F : Ladder coord N J H B₀) (h : TwoStep Γ coord ρ)
    (inj : Function.Injective coord) (hr : 0 < ρ) :
    ∃ (l : ℕ) (r : ℝ), 0 < r ∧ Discrete Γ coord F.top r ∧ Threshold d F.top r l := by
  obtain ⟨l,hd,ht⟩ := h.supplies inj hr F.top
  exact ⟨l,ρ,hr,hd,ht⟩

theorem rational_gap {x : ℝ} (hm : 0 < M) (hi : ∃ z : ℤ, (M:ℝ)*x = z)
    (hs : |x| < 1/(M:ℝ)) : x = 0 := by
  obtain ⟨z,hz⟩ := hi
  have hp : 0 < (M:ℝ) := by positivity
  have h : |(z:ℝ)| < 1 := by
    rw [← hz,abs_mul,abs_of_pos hp,mul_comm]
    exact (lt_div_iff₀ hp).mp hs
  have ht : |z| < 1 := by exact_mod_cast h
  have he : z = 0 := by rw [abs_lt] at ht; omega
  rw [he,Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hp.ne'

theorem Ladder.rational_supplies (F : Ladder coord N J H B₀) (inj : Function.Injective coord)
    (hm : 0 < M) (horizontal : Finset (Fin d))
    (law : ∀ i ∈ horizontal, ∀ x y, coord (x*y) i = coord x i + coord y i)
    (central : ∀ x y, (∀ i ∈ horizontal, coord x i = coord y i) →
      (y⁻¹*x ∈ Subgroup.center G ∧ ∀ i, coord (y⁻¹*x) i = coord x i - coord y i))
    (integral : ∀ x ∈ Γ, ∀ i, ∃ z : ℤ, (M:ℝ)*coord x i = z) :
    ∃ (l : ℕ) (r : ℝ), 0 < r ∧ Discrete Γ coord F.top r ∧ Threshold d F.top r l := by
  let t : TwoStep Γ coord (1/(M:ℝ)) :=
    ⟨horizontal,law,central,fun x hx i => rational_gap hm (integral x hx i)⟩
  exact F.supplies t inj (by positivity)
end
end Liouville.Tower.Closure
