import Liouville.StrongClosureVariation
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

open Liouville.Collision (cost cost_nonneg)
variable {A R' : ℝ}

omit [Group G] in
theorem Poly.regular (hp : Poly coord N E) (hA : 0 < A) (hB : 0 ≤ B)
    (hb : ∀ y, |y-t| ≤ A*(N+1) → ∀ i, |coord (E y) i| ≤ B)
    (hL : L ≤ A) (hr : cost 1 (1+N) N B * (L/A) ≤ ρ/4) :
    Regular coord N B ρ t L E := by
  refine ⟨hp,?_,?_⟩
  · intro x hx i
    apply hb x _ i
    linarith only [hx,hL,mul_nonneg hA.le (Nat.cast_nonneg (α:=ℝ) N)]
  intro x hx i
  obtain ⟨f,hf,he⟩ := hp i
  have hu := variation hf hA (zero_le_one) hB
    (t:=t) (x:=x) (fun y hy => by rw [← he]; exact hb y hy i)
    (by simpa only [mul_one] using hx.trans hL)
  rw [he,he]
  exact hu.2.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hA.le)
    (cost_nonneg zero_lt_one (by positivity) hB N)).trans hr)

theorem grid_length (hm : 0 < M) (ha : (a:ℝ) ≤ 2*R') (hb : (b:ℝ) ≤ 2*R')
    (N : ℕ) : 1/(M:ℝ)*a*b*(N+1) ≤ (2*R')^2*(N+1) := by
  have ht : 1/(M:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hm
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    ((mul_le_of_le_one_left (by positivity) ht).trans ha) hb
    (by positivity) ((Nat.cast_nonneg _).trans ha)) (by positivity)

/-- Horizontal discreteness first, then central discreteness after the
horizontal coordinates have become equal. -/
structure TwoStep (Γ : Subgroup G) (coord : G → Fin d → ℝ) (ρ : ℝ) where
  horizontal : Finset (Fin d)
  law : ∀ i ∈ horizontal, ∀ x y, coord (x*y) i = coord x i + coord y i
  central : ∀ x y, (∀ i ∈ horizontal, coord x i = coord y i) →
    (y⁻¹*x ∈ Subgroup.center G ∧ ∀ i, coord (y⁻¹*x) i = coord x i - coord y i)
  gap : ∀ x ∈ Γ, ∀ i, |coord x i| < ρ → coord x i = 0

theorem TwoStep.discrete (h : TwoStep Γ coord ρ) (hi : Function.Injective coord) (B : ℝ) :
    Discrete Γ coord B ρ := by
  intro x y z _ _ he ha
  have hx (i) (horiz : i ∈ h.horizontal) : coord x i = coord y i := by
    have one : coord 1 i = 0 := by
      have hb := h.law i horiz 1 1
      simp only [one_mul] at hb
      linarith
    have inv (u : G) : coord u⁻¹ i = -coord u i := by
      have hb := h.law i horiz u⁻¹ u
      rw [inv_mul_cancel,one] at hb
      linarith
    have ht : coord (z⁻¹*(y⁻¹*x)*z) i = coord x i - coord y i := by
      rw [h.law i horiz,h.law i horiz,h.law i horiz,inv,inv]
      ring
    exact sub_eq_zero.mp (ht.symm.trans (h.gap _ ha i (by rw [ht]; exact he i)))
  obtain ⟨hc,hh⟩ := h.central x y hx
  rw [Subgroup.mem_center_iff.mp hc z⁻¹,mul_assoc,inv_mul_cancel,mul_one] at ha
  apply hi
  funext i
  exact sub_eq_zero.mp ((hh i).symm.trans (h.gap _ ha i (by rw [hh]; exact he i)))
end
end Liouville.Tower.Closure
