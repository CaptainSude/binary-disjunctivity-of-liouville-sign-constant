import Liouville.StrongClosureRules
import Liouville.CollisionInterpolation
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

variable {A D x : ℝ}
open Polynomial
open Liouville.Collision (cost cost_nonneg interpolate)

theorem variation {f : ℝ[X]} (hf : f.natDegree ≤ N) (hA : 0 < A) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hb : ∀ y, |y-t| ≤ A*(N+1) → |f.eval y| ≤ B)
    (hx : |x-t| ≤ A*D) :
    |f.eval x| ≤ cost 1 (D+N) N B ∧
    |f.eval x - f.eval t| ≤ cost 1 (D+N) N B * (|x-t|/A) := by
  let g := f.comp (C t + C A * Polynomial.X)
  have hg : g.natDegree ≤ N := by
    have hm := natDegree_C_mul_le A Polynomial.X
    rw [natDegree_X] at hm
    unfold g
    rw [natDegree_comp]
    have hl := natDegree_add_le (C t) (C A * Polynomial.X)
    rw [natDegree_C] at hl
    simpa using Nat.mul_le_mul hf (hl.trans (max_le (by decide) hm))
  let S := (range (N+1)).image (fun n : ℕ => (n:ℝ))
  have hs : S.card = N+1 := by
    rw [show S = (range (N+1)).image (fun n : ℕ => (n:ℝ)) from rfl,
      card_image_of_injective _ Nat.cast_injective,card_range]
  have sep (u : ℝ) (hu : u ∈ S) (v : ℝ) (hv : v ∈ S) (hne : u ≠ v) : 1 ≤ |u-v| := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    have hh : (a:ℤ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact_mod_cast Int.one_le_abs hh
  have bound (u) (hu : u ∈ S) : |u| ≤ (N:ℝ) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ha)
  have hv : |(x-t)/A| ≤ D := by
    rw [abs_div,abs_of_pos hA,div_le_iff₀ hA,mul_comm]
    exact hx
  have eval (u : ℝ) : g.eval u = f.eval (t+A*u) := by
    unfold g
    rw [eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X]
  have H := interpolate zero_lt_one (by positivity : 0 ≤ D+N)
    id ((x-t)/A) 0 N hg hs sep
    (fun u hu => (abs_sub _ _).trans (add_le_add hv (bound u hu)))
    (fun u hu => (abs_sub _ _).trans (add_le_add (by simpa using hD) (bound u hu))) hB
    (by
      intro u hu
      rw [eval]
      apply hb
      rw [add_sub_cancel_left,abs_mul,abs_of_pos hA]
      exact mul_le_mul_of_nonneg_left ((bound u hu).trans (by linarith)) hA.le)
  rw [eval,eval,mul_div_cancel₀ _ hA.ne',add_sub_cancel,mul_zero,add_zero,
    sub_zero,abs_div,abs_of_pos hA] at H
  exact H
end
end Liouville.Tower.Closure
