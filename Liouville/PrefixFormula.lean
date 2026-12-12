import Liouville.PrefixAbel
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

open Explicit DirichletBounds
open scoped Classical
def pole (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then 1 else 0

def Estimate (χ : DirichletCharacter ℂ q) := ∃ C : ℝ, 0 < C ∧
  ∀ᶠ x : ℝ in atTop, ∀ v : ℝ,
    ‖psiSum χ x v - pole χ * main x v‖ ≤ C*x^((3:ℝ)/4)*(Real.log (x*(2+|v|)))^3

def FormulaInput := ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, Estimate χ

theorem pole_bound (χ : DirichletCharacter ℂ q) : ‖pole χ‖ ≤ 1 := by
  unfold pole
  split <;> simp

theorem FormulaInput.all (h : FormulaInput) : AllPsi := by
  intro q hq χ
  obtain ⟨C,hc,he⟩ := h q hq χ
  refine ⟨C,hc,?_⟩
  filter_upwards [he,eventually_ge_atTop 0] with x hx hp
  intro v
  apply (norm_le_norm_sub_add _ (pole χ * main x v)).trans
  rw [add_comm,norm_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (pole_bound χ)).trans
    (main_norm hp v)) (hx v)

theorem FormulaInput.trivial (h : FormulaInput) : PsiEstimate := by
  obtain ⟨C,hc,he⟩ := h 1 one_pos 1
  refine ⟨C,hc,?_⟩
  filter_upwards [he] with x hx
  intro v
  have ho (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 := by
    rw [show (n : ZMod 1) = 1 by exact Subsingleton.elim _ _,map_one]
  simpa only [psiSum,ho,one_mul,pole,ite_true,psi] using hx v

theorem integers_eq (N : ℕ) : integers ((N:ℝ)+1) = insert 0 (Ioc 0 N) := by
  ext n
  simp only [integers,mem_filter,mem_range,mem_insert,mem_Ioc]
  rw [← Nat.cast_succ,Nat.floor_natCast,Nat.cast_lt]
  omega
end
end Liouville.Prefix
