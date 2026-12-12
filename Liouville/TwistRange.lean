import Liouville.TwistPNT
namespace Liouville.Explicit
open Finset Filter Topology Spectrum
noncomputable section

theorem freq {A Y v : ℝ} {k d : ℕ} (ha : 0 < A) (hy : 1 ≤ Y)
    (hl : Real.log (2+A)+(k:ℝ) ≤ Real.log Y)
    (hh : 1 ≤ Real.log Y) (hv : |v| ≤ A*Y^k) :
    Real.log (2+|v|)^d ≤ Real.log Y^(2*d) := by
  have he : 2+|v| ≤ (2+A)*Y^k := by linarith [one_le_pow₀ hy (n := k)]
  have ht := Real.log_le_log (by positivity) he
  have hp : 0 < Y := by linarith
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at ht
  rw [pow_mul]
  apply pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg v])) _ d
  have hn := Real.log_nonneg (by linarith : 1 ≤ 2+A)
  nlinarith

theorem Formula.twists (h : Formula) : PrimeTwists := by
  obtain ⟨c,d,hc,he⟩ := h
  intro Y P Q hy hb D
  obtain ⟨hp,hd,hq⟩ := hb
  have hs := (tendsto_rpow_neg_atTop hc).comp hp
  have hl := Real.tendsto_log_atTop.comp hy
  have ha : 0 < 513*spacing := mul_pos (by norm_num) spacing_pos
  obtain ⟨r,hr⟩ := eventually_atTop.1 he
  refine ⟨32,c,by norm_num,hc,?_⟩
  filter_upwards [hq,hp.eventually (eventually_ge_atTop 2),hp.eventually (eventually_ge_atTop r),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6)),hy.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop 1),hl.eventually (eventually_ge_atTop
      (Real.log (2+513*spacing)+((D*4+1:ℕ):ℝ))),hd (2*d)] with i hq' hp' hr' hs' hy' hh' hl' hd'
  have hu (v : ℝ) (hv : |v| ≤ (513*spacing)*Y i^(D*4+1)) (x : ℝ) (hx : P i ≤ x)
      (_ : x ≤ 2*P i) : ‖theta x v - main x v‖ ≤ x*x^(-c) :=
    hr x (hr'.trans hx) v ((freq ha hy' hl' hh' hv).trans (hd'.trans hx))
  have hw := lower_card hp' hc (show Full (Q i) (P i) from hq') hs'.le
    (hu 0 (by rw [abs_zero]; exact mul_nonneg ha.le (pow_nonneg (by linarith) _)))
  exact fun v hv => estimate hp' hc hq' hw (hu v hv)

end
end Liouville.Explicit
