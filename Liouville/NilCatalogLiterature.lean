import Liouville.NilCatalogBridge
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY


namespace Family
variable (D : Family)

/-- The bounded dual-norm approximation from Green–Tao, Linear equations
in primes, Prop. 11.2, in its interval form as used by Tao–Teräväinen
(arXiv:2107.02158, p. 36). Real parts suffice for real rows. -/
def DualInput (k : ℕ) :=
  ∀ d, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ L, ∀ a ∈ D.rows d, ∃ b : Row,
      (∀ t < L, |a t - b t| ≤ ε) ∧
      ∀ f : Fin L → ℝ, |Interval.corr f b| ≤ C * gauge k f

theorem direct {k : ℕ} (h : D.DualInput k) : D.DirectInput k := by
  intro d ε he
  obtain ⟨C,hc,ht⟩ := h d ε he
  refine ⟨C,hc,?_⟩
  intro L a ha f
  obtain ⟨b,hb,hb'⟩ := ht L a ha
  have hr : |Interval.corr f (a-b)| ≤ ε * ((∑ i, |f i|)/(L:ℝ)) := by
    rw [Interval.corr,abs_div,Nat.abs_cast,← mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb i i.isLt) (abs_nonneg _)
  have ht' : Interval.corr f a = Interval.corr f (a-b) + Interval.corr f b := by
    simp only [Interval.corr,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div,sub_add_cancel]
  rw [ht']
  exact (abs_add_le _ _).trans (add_le_add hr (hb' f))

/-- Fixed circle factor with the triangular distance observable, evaluated
along the rotations (n+1)/(2L). It reads the normalized initial segment. -/
def Segments :=
  ∃ d, ∀ L : ℕ, ∃ a ∈ D.rows d, ∀ t < L, a t = ((t:ℝ)+1)/L

theorem clocks (h : D.Segments) : D.Clocks := by
  obtain ⟨d,hd⟩ := h
  intro δ hδ
  obtain ⟨e,he⟩ := D.binary d d (1/δ) (by positivity)
  refine ⟨e,?_⟩
  intro L c
  obtain ⟨a,ha,hb⟩ := hd L
  let F (x : ℝ) := min 1 (max ((x-(c:ℝ)/L)/δ) 0)
  have hF (x : ℝ) : 0 ≤ F x ∧ F x ≤ 1 := ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩
  have hl (x y z w : ℝ) : |F x-F z| ≤ 1/δ*(|x-z|+|y-w|) := by
    unfold F
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hδ,
      one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hδ.le
  refine ⟨_,he (fun x _ => 1-F x) (by
    intro x _
    rw [abs_of_nonneg (sub_nonneg.mpr (hF x).2)]
    exact sub_le_self _ (hF x).1) (by
      intro x y z w
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact hl x y z w) a ha a ha,_,he (fun x _ => F x)
      (fun x _ => by rw [abs_of_nonneg (hF x).1]; exact (hF x).2) hl a ha a ha,?_⟩
  intro t ht
  suffices hw : F (a t) = ramp L c δ t by exact ⟨congrArg (1-·) hw,hw⟩
  have hL : 0 < (L:ℝ) := by exact_mod_cast (Nat.zero_le t).trans_lt ht
  rw [hb t ht]
  unfold F ramp
  rw [← sub_div,div_div,mul_comm]
  by_cases hc : c ≤ t + 1
  · rw [Nat.cast_sub hc,Nat.cast_add,Nat.cast_one,max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hc)) (by positivity)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc),Nat.cast_zero,zero_div,max_eq_right]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hc))
    (by positivity)
end Family
end
end Liouville.NilCatalog
