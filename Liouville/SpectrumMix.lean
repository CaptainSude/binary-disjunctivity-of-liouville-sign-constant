import Liouville.SpectrumWindow
namespace Liouville.Spectrum
open MeasureTheory Collision Filter Topology
noncomputable section

theorem cutoff_error {Y : ℝ} (hy : 0 < Y) (D : ℕ) :
    32*(16*(Y^D)^2/((cutoff Y D:ℝ)+1)) ≤ Graph.tailError Y D := by
  have he : 512*(Y^D)^4*Y ≤ (cutoff Y D:ℝ) := Nat.le_ceil _
  unfold Graph.tailError
  field_simp
  linarith

theorem scale {Y T : ℝ} (hy : 0 < Y) (ht : T = 32*Y) (C ε a b : ℝ) (D : ℕ) :
    32*(4*(2*C^2)*(a/T*(b/T)) + 2*ε^2*Real.sqrt (a/T*(b/T)) +
      16*(Y^D)^2/((cutoff Y D:ℝ)+1)) ≤
      C^2/4*(a/Y*(b/Y)) + 2*ε^2*Real.sqrt (a/Y*(b/Y)) + Graph.tailError Y D := by
  rw [mul_add]
  apply add_le_add _ (cutoff_error hy D)
  rw [show a/T*(b/T) = (a/Y*(b/Y))/32^2 by rw [ht]; ring,
    Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 32^2),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 32)]
  exact le_of_eq (by ring)

theorem PrimeBound.mix {A : Mesh} {G : Graph A} {D : ℕ} {C ε : ℝ}
    (hb : PrimeBound G D C ε) : G.ContinuousMix D (C^2/4) (2*ε^2) := by
  intro U V hu hv
  have hy := A.positive
  letI : Fact (0 < 32*A.Y) := ⟨by positivity⟩
  exact (compare_avg G rfl hu hv).trans ((mul_le_mul_of_nonneg_left (avg_bound hb rfl hu hv)
    (by norm_num : (0:ℝ) ≤ 32)).trans (scale hy rfl C ε _ _ D))

end
end Liouville.Spectrum
