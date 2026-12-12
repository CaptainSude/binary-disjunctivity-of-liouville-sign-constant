import Liouville.ReturnTrace
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x W d : ℕ}

def powerAt (hx : 2 ≤ x) (W d r : ℕ) (f : Row) :=
  ∑ j : Index x W, (layout hx W).μ j * gridNorm d j r f ^ (2^d)

def normAt (hx : 2 ≤ x) (W d r : ℕ) (f : Row) :=
  (powerAt hx W d r f) ^ (((2^d : ℕ):ℝ)⁻¹)

theorem powerAt_pos (hx : 2 ≤ x) (W : ℕ) (hd : 0 < d) (r : ℕ) (f : Row) :
    0 ≤ powerAt hx W d r f := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg ((layout hx W).pos j) (pow_nonneg (gauge_pos hd _) _)

theorem normAt_pos (hx : 2 ≤ x) (W : ℕ) (hd : 0 < d) (r : ℕ) (f : Row) :
    0 ≤ normAt hx W d r f := Real.rpow_nonneg (powerAt_pos hx W hd r f) _

theorem normAt_power (hx : 2 ≤ x) (W : ℕ) (hd : 0 < d) (r : ℕ) (f : Row) :
    normAt hx W d r f ^ (2^d) = powerAt hx W d r f := by
  rw [normAt,← Real.rpow_mul_natCast (powerAt_pos hx W hd r f),inv_mul_cancel₀
    (by positivity),Real.rpow_one]

theorem gridNorm_one (j : Index x W) (d : ℕ) (f : Row) :
    gridNorm d j 1 f = gauge d (restrict W (j.val*W-1) f) := by
  have e : size j 1 = W := by simp [size,offset]
  unfold gridNorm subrow
  generalize size j 1 = L at *
  subst L
  simp [offset]
  rfl

theorem ReturnCatalog.first {a : ℝ} {X : ℕ → ℕ} (P : ReturnCatalog a X)
    (i n : ℕ) (f : Row) :
    normAt (P.large n) (returnWidth a P.b i (X n)) P.d 1 f ^ (2^P.d) =
      ((P.scheme i).tiles n).total f := by
  rw [normAt_power _ _ P.degree,powerAt]
  simp_rw [gridNorm_one]
  rfl

end
end Liouville.Interval
