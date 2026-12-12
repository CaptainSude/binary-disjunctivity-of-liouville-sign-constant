import Liouville.FaceCS
namespace Liouville.Interval
open Finset
noncomputable section
variable {k L : ℕ}

def diagonal (k : ℕ) (f : Fin L → ℝ) := mixed (k := k) (fun _ => f)

theorem diag_pos (hk : 0 < k) (f : Fin L → ℝ) : 0 ≤ diagonal k f := by
  have h := double_left (⟨0,hk⟩ : Fin k) (fun _ => f)
  unfold diagonal
  change mixed (left (⟨0,hk⟩ : Fin k) (fun _ => f)) ≥ 0
  rw [h]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem compress (hk : 0 < k) (s : Vertex k) (F : Family k L)
    (hs : ∀ A, F A = F (A ∩ s)) :
    |mixed F| ^ (2^s.card) ≤ ∏ A ∈ s.powerset, diagonal k (F A) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    have e : F = fun _ => F ∅ := funext fun A => by simpa using hs A
    simp only [card_empty,pow_zero,pow_one,powerset_empty,prod_singleton]
    rw [e]
    exact le_of_eq (abs_of_nonneg (diag_pos hk _))
  | @insert i s hi ih =>
    have hl : ∀ A, left i F A = left i F (A ∩ s) := by
      intro A
      unfold left
      rw [hs (A.erase i),hs ((A ∩ s).erase i)]
      congr 1
      ext j
      simp only [mem_inter,mem_erase,mem_insert]
      tauto
    have hr : ∀ A, right i F A = right i F (A ∩ s) := by
      intro A
      unfold right
      rw [hs (insert i A),hs (insert i (A ∩ s))]
      congr 1
      ext j
      simp only [mem_inter,mem_insert]
      tauto
    have l := ih _ hl
    have r := ih _ hr
    have leq : ∏ A ∈ s.powerset, diagonal k (left i F A) =
        ∏ A ∈ s.powerset, diagonal k (F A) := by
      apply prod_congr rfl
      intro A hA
      rw [left,erase_eq_of_notMem (fun h => hi (mem_powerset.mp hA h))]
    rw [leq] at l
    rw [card_insert_of_notMem hi,pow_succ',pow_mul,sq_abs,prod_powerset_insert hi]
    apply (pow_le_pow_left₀ (sq_nonneg _) (reflect i F) (2^s.card)).trans
    rw [mul_pow]
    have h₁ : 0 ≤ mixed (left i F) := by rw [double_left]; exact sum_nonneg fun _ _ => sq_nonneg _
    have h₂ : 0 ≤ mixed (right i F) := by rw [double_right]; exact sum_nonneg fun _ _ => sq_nonneg _
    rw [← abs_of_nonneg h₁,← abs_of_nonneg h₂]
    exact mul_le_mul l r (by positivity) (prod_nonneg fun _ _ => diag_pos hk _)

def root (k : ℕ) (f : Fin L → ℝ) := (diagonal k f) ^ (((2^k : ℕ):ℝ)⁻¹)

theorem root_pos (hk : 0 < k) (f : Fin L → ℝ) : 0 ≤ root k f :=
  Real.rpow_nonneg (diag_pos hk f) _

theorem root_power (hk : 0 < k) (f : Fin L → ℝ) : root k f ^ (2^k) = diagonal k f :=
  Real.rpow_inv_natCast_pow (diag_pos hk f) (by positivity)

theorem gowers_cs (hk : 0 < k) (F : Family k L) :
    |mixed F| ≤ ∏ A, root k (F A) := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (prod_nonneg fun _ _ => root_pos hk _)
    (show (2:ℕ)^k ≠ 0 by positivity)).mp
  rw [← prod_pow]
  simp_rw [root_power hk]
  simpa using compress hk univ F (fun A => by simp)

end
end Liouville.Interval
