import Liouville.ScaleTransfer
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

def DyadicMean : Prop :=
  ∀ (A : Scales) (q D : ℕ), 0 < q → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ p : Tone q, p.allowed (A.X n) D →
      ∑ t ∈ Ico (A.X n) (2*A.X n), |raw p.twisted (A.H n) t| ≤
        ε*A.X n*A.H n

theorem DyadicMean.twist (h : DyadicMean) : TwistMean := by
  intro A q D k hq hk ε he
  filter_upwards [h (A.dyad hk (r := 1) one_pos) q D hq (ε/3) (by positivity),
    h (A.dyad hk (r := 2) (by decide)) q D hq (ε/3) (by positivity)] with n h₁ h₂
  intro p hp
  have h₃ : p.allowed (2*A.X n) D := hp.trans (by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show A.X n ≤ 2*A.X n by omega))
  simp only [Scales.dyad, Scales.transfer,one_mul] at h₁ h₂
  have hu := add_le_add (h₁ p hp) (h₂ p h₃)
  rw [sum_Ico_consecutive _ (by omega) (by omega)] at hu
  apply le_trans _ (hu.trans (le_of_eq (show ε/3*A.X n*((A.H n/k:ℕ):ℝ) +
    ε/3*((2*A.X n:ℕ):ℝ)*((A.H n/k:ℕ):ℝ) = ε*A.X n*((A.H n/k:ℕ):ℝ) by push_cast; ring)))
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) (fun _ _ _ => abs_nonneg _)

end
end Liouville.Sliding
