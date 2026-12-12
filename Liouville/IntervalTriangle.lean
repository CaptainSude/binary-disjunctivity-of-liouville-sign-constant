import Liouville.BoxInequality
namespace Liouville.Interval
open Finset
noncomputable section
variable {k L : ℕ}

def chooseSide (s : Finset (Vertex k)) (f g : Fin L → ℝ) : Family k L :=
  fun A => if A ∈ s then f else g

theorem choose_prod (s : Finset (Vertex k)) (f g : Vertex k → ℝ) :
    (∏ A, if A ∈ s then f A else g A) =
      (∏ A ∈ s, f A) * ∏ A ∈ univ \ s, g A := by
  rw [prod_ite]
  congr 2 <;> ext A <;> simp

theorem expansion (k : ℕ) (f g : Fin L → ℝ) :
    diagonal k (f+g) = ∑ s : Finset (Vertex k), mixed (chooseSide s f g) := by
  unfold diagonal mixed
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [Pi.add_apply,prod_add,powerset_univ]
  apply sum_congr rfl
  intro s _
  symm
  simp only [chooseSide,ite_apply]
  exact choose_prod _ _ _

theorem triangle (hk : 0 < k) (f g : Fin L → ℝ) :
    root k (f+g) ≤ root k f + root k g := by
  apply (pow_le_pow_iff_left₀ (root_pos hk _) (add_nonneg (root_pos hk _) (root_pos hk _))
    (show (2:ℕ)^k ≠ 0 by positivity)).mp
  have h : (root k f + root k g)^(2^k) = ∏ _ : Vertex k, (root k f + root k g) := by
    simp [Vertex]
  rw [root_power hk,expansion,h,prod_add,powerset_univ]
  apply sum_le_sum
  intro s _
  apply (le_abs_self _).trans
  apply (gowers_cs hk _).trans_eq
  simp only [chooseSide,apply_ite (root k)]
  exact choose_prod _ _ _

def gauge (k : ℕ) (f : Fin L → ℝ) := root k f / root k (fun _ : Fin L => 1)

theorem gauge_pos (hk : 0 < k) (f : Fin L → ℝ) : 0 ≤ gauge k f :=
  div_nonneg (root_pos hk _) (root_pos hk _)

theorem gauge_sub (hk : 0 < k) (f g : Fin L → ℝ) :
    gauge k f ≤ gauge k g + gauge k (f-g) := by
  unfold gauge
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (root_pos hk _)
  simpa using triangle hk g (f-g)

theorem gauge_power (hk : 0 < k) (f : Fin L → ℝ) :
    gauge k f ^ (2^k) = diagonal k f / Fintype.card (Box k L) := by
  rw [gauge,div_pow,root_power hk,root_power hk]
  simp [diagonal,mixed]

end
end Liouville.Interval
