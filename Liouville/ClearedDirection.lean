import Liouville.SystemDescent
namespace Liouville.Subgrid
open Finset Interval
noncomputable section
variable {k d m : ℕ} {G : Type} [Group G] {S : System k G} {C : ℝ}

def multiplier (k d : ℕ) := d.factorial^k

theorem multiplier_pos (k d : ℕ) : 0 < multiplier k d := pow_pos (Nat.factorial_pos _) _

theorem multiplier_cast (k d : ℕ) : (multiplier k d:ℝ) = clearing k d := by
  simp [multiplier,clearing]

theorem clearing_ge (k d : ℕ) : 1 ≤ clearing k d := by
  rw [← multiplier_cast]
  exact_mod_cast (show 1 ≤ multiplier k d from multiplier_pos k d)

def Direction.scaleBy (D : Direction G) (q : ℝ) (hq : 0 < q) : Direction G where
  χ g := q * D.χ g
  add x y := by rw [D.add,mul_add]
  line t := D.line (t/q)
  mul a b := by rw [add_div,D.mul]
  section_eq t := by rw [D.section_eq,mul_div_cancel₀ _ hq.ne']

theorem Direction.same_kernel (D : Direction G) (q : ℝ) (hq : 0 < q) :
    (D.scaleBy q hq).kernel = D.kernel := by
  ext g
  change q*D.χ g = 0 ↔ D.χ g = 0
  simp [hq.ne']

theorem poly_scale (c : Index k d → ℝ) (q : ℝ) (z : Fin k → ℝ) :
    poly (fun i => q*c i) z = q * poly c z := by
  simp only [poly,mul_sum,mul_assoc]

namespace Horizontal
variable (U : Horizontal S d m C)

def cleared (hc : 0 ≤ C) : Horizontal S d (m*multiplier k d) C where
  D := U.D.scaleBy (clearing k d) (zero_lt_one.trans_le (clearing_ge _ _))
  rank := U.rank
  period := by
    have hp := zero_lt_one.trans_le (clearing_ge k d)
    change U.D.line (((m*multiplier k d:ℕ):ℝ)/clearing k d) ∈ S.lattice
    rw [Nat.cast_mul,multiplier_cast,mul_div_cancel_right₀ _ hp.ne']
    exact U.period
  lip := by
    intro φ hφ t u w
    apply (U.lip φ hφ (t/clearing k d) (u/clearing k d) w).trans
    apply mul_le_mul_of_nonneg_left _ hc
    rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le (clearing_ge k d))]
    exact div_le_self (abs_nonneg _) (clearing_ge k d)
  lift := by
    intro c hs
    have h := U.lift (fun i => (clearing k d)⁻¹*c i) (by
      intro i hi
      simp only [hs i hi,mul_zero])
    simp only [poly_scale] at h
    simp only [← div_eq_inv_mul] at h
    exact h

theorem cleared_reads (hc : 0 ≤ C) {g : Path k G} {c : Index k d → ℝ}
    (h : U.Reads g c) :
    (U.cleared hc).Reads g (fun i => clearing k d * c i) := by
  obtain ⟨hs,t,ht⟩ := h
  refine ⟨fun i hi => ?_,clearing k d*t,fun n => ?_⟩
  · change clearing k d * c i = 0
    rw [hs i hi,mul_zero]
  change clearing k d * U.D.χ (g n) = _
  rw [ht,mul_add,poly_scale]

end Horizontal
end
end Liouville.Subgrid
