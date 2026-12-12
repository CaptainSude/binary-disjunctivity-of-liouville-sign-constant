import Liouville.NewtonBox
namespace Liouville.Subgrid
open Finset Interval
noncomputable section
variable {k d r : ℕ}

theorem deg_pos {a : Multi k d} (ha : a ≠ 0) : 1 ≤ deg a := by
  by_contra! h
  apply ha
  funext i
  have ht : (a i).val ≤ deg a := single_le_sum (f := fun j => (a j).val)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact Fin.ext (by change (a i).val = 0; omega)

theorem convert_support {y : Multi k d → ℝ} (hy : ∀ a, r+1 ≤ deg a → y a = 0)
    (a : Multi k d) (ha : r < deg a) : convertBasis y a = 0 := by
  apply sum_eq_zero
  intro m _
  by_cases h : changeEntry m a = 0
  · simp [h]
  rw [hy m (ha.trans_le (change_degree h)),mul_zero]

theorem separate_constant (w : Multi k d → ℝ) (z : Fin k → ℝ) :
    (∑ a, w a * monomial a z) = w 0 + poly (fun i : Index k d => w i.val) z := by
  rw [← extend_sum]
  have he (a : Multi k d) :
      w a * monomial a z = (if a = 0 then w 0 else 0) +
        extendZero (fun i : Index k d => w i.val) a * monomial a z := by
    by_cases ha : a = 0
    · subst a
      simp [extendZero,deg,monomial]
    simp [extendZero,ha,deg_pos ha]
  simp_rw [he]
  rw [sum_add_distrib]
  simp

theorem difference_polynomial {F : BoxTest k} (hr : r ≤ d) (hf : differences (r+1) F) :
    ∃ c : Index k d → ℝ, supports r c ∧ ∃ t : ℝ, ∀ n,
      F n = t + poly c (fun i => n i) := by
  obtain ⟨y,hy,he⟩ := newton_box (Nat.succ_le_succ hr) hf
  let c := fun i : Index k d => convertBasis y i.val
  have hp : 0 < clearing k d := zero_lt_one.trans_le (clearing_ge k d)
  refine ⟨fun i => (clearing k d)⁻¹*c i,fun i hi => ?_,(clearing k d)⁻¹*convertBasis y 0,
    fun n => ?_⟩
  · unfold c
    simp only [convert_support hy _ hi,mul_zero]
  rw [poly_scale,← mul_add,he,← separate_constant,← choose_poly,inv_mul_cancel_left₀ hp.ne']

variable {G : Type} [Group G] {S : System k G} {m : ℕ} {C : ℝ}

theorem Horizontal.reads_of_difference (U : Horizontal S d m C) (hr : U.rank ≤ d)
    {g : Path k G} (hg : differences (U.rank+1) (fun n => U.D.χ (g n))) :
    ∃ c, U.Reads g c := difference_polynomial hr hg

end
end Liouville.Subgrid
