import Liouville.TwistWindow
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

variable {q L X H k : ℕ} {η δ C ε : ℝ} {P : Fin L → Tone q}

theorem Resonance.absorb {x : ℕ} (h : Resonance P H x C η)
    (he : 0 < η) (hk : 8*C*L ≤ (k:ℝ)*η) (hm : 0 < H/k) :
    η/4*H*((H/k:ℕ):ℝ) ≤ C*∑ j, volume (P j).twisted (H/k) H x := by
  let M : ℝ := ((H/k:ℕ):ℝ)
  have hu : M*k ≤ H := by unfold M; exact_mod_cast Nat.div_mul_le_self H k
  have hp : 0 ≤ M := by unfold M; positivity
  have hb : C*(L*(M*(2*M))) ≤ η/4*H*M := by
    calc
      _ = 8*C*L*(M*M/4) := by ring
      _ ≤ k*η*(M*M/4) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = η/4*(M*k)*M := by ring
      _ ≤ _ := by gcongr
  linarith only [h.bound hm,hb]

theorem sparse_modes {S : Finset ℕ} (hs : Spaced X H S) (hh : H ≤ X)
    (hc : 0 < C) (he : 0 < η) (hk : 8*C*L ≤ (k:ℝ)*η) (hm : 0 < H/k)
    (hr : ∀ x ∈ S, Resonance P H x C η) (hb : C*L*ε ≤ η*δ/4)
    (ht : ∀ j, ∑ t ∈ Ico X (3*X), |raw (P j).twisted (H/k) t| ≤ ε*X*((H/k:ℕ):ℝ)) :
    (S.card:ℝ)*H ≤ δ*X := by
  let M := H/k
  have ha := sum_le_sum (s := S) fun x hx => (hr x hx).absorb he hk hm
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at ha
  have hu := sum_le_sum (s := univ) fun j _ =>
    (volume_sum hs hh (P j).twisted M).trans (ht j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have h := ha.trans (mul_le_mul_of_nonneg_left hu hc.le)
  have hp : 0 < M := hm
  apply le_of_mul_le_mul_right _ (by positivity : 0 < η/4*(M:ℝ))
  calc
    _ = S.card*(η/4*H*M) := by ring
    _ ≤ _ := h
    _ = C*L*ε*(X*(M:ℝ)) := by ring
    _ ≤ η*δ/4*(X*(M:ℝ)) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

theorem Scales.eventually_le (A : Scales) : ∀ᶠ n in atTop, A.H n ≤ A.X n := by
  filter_upwards [A.short.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    A.large.eventually (eventually_gt_atTop 1), A.long.eventually (eventually_gt_atTop 1)]
    with n h hx hh
  have hx' : (1:ℝ) < A.X n := by exact_mod_cast hx
  have hh' : (1:ℝ) < A.H n := by exact_mod_cast hh
  have hl := (div_lt_iff₀ (Real.log_pos hx')).mp h
  rw [one_mul] at hl
  exact_mod_cast ((Real.log_lt_log_iff (by linarith : (0:ℝ)<A.H n)
    (by linarith : (0:ℝ)<A.X n)).mp hl).le

end
end Liouville.Sliding
