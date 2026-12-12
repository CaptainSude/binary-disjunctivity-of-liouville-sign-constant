import Liouville.TowerParametersBase
namespace Liouville.Tower
open Schedule
noncomputable section
variable {W J d k H a B u n : ℕ}

namespace Parameters

theorem assemble (ha : 0 < a) (hn : 0 < n)
    (hr : 32*a*(2*J+1)*(2*rootCost d k) ≤ n) (hu : u ≤ W)
    (hl : scale J d k H B*a ≤ u) (hq : scale J d k H B*a*W ≤ u^2)
    (ht : ClusterPack.cost (2*(18*d)) k * levelSize J u n 0 ≤ W) :
    Parameters W J d k H a B u n := by
  let R := scale J d k H B
  have hh : R ≤ u := (Nat.le_mul_of_pos_right _ ha).trans hl
  have hv : R*W ≤ u^2 :=
    (Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ ha)).trans hq
  have big {x : ℕ} (h : x ≤ R) : x*a ≤ u :=
    (Nat.mul_le_mul_right a h).trans hl
  have huge {x : ℕ} (h : x ≤ R) : x*a*W ≤ u^2 :=
    (Nat.mul_le_mul_right W (Nat.mul_le_mul_right a h)).trans hq
  have wide {x : ℕ} (h : x ≤ R) : x*W ≤ u^2 :=
    (Nat.mul_le_mul_right W h).trans hv
  refine ⟨scale_pos.trans_le hh,hn,?_,?_,step hn,fun j _ => lower_of_pos hn j,
    ?_,ht,?_,?_,hr,?_,?_,?_⟩
  · unfold R scale at hh
    omega
  · rw [← mul_assoc, mul_right_comm]
    exact wide (by unfold R scale; omega)
  · unfold R scale at hh
    omega
  · rw [show 48*k*(W*(2*(2*H)+1))*rootCost d k*vertexCost d k =
      48*k*(2*(2*H)+1)*rootCost d k*vertexCost d k*W by ring]
    exact wide (by unfold R scale; omega)
  · rw [show 32*a*(2*rootCost d k)*k*(W*(2*(2*H)+1)) =
      32*(2*rootCost d k)*k*(2*(2*H)+1)*a*W by ring]
    exact huge (by unfold R scale; omega)
  · unfold R scale at hh
    omega
  · rw [show 32*a*(2*J+1)*(2*H+1)*k = 32*(2*J+1)*(2*H+1)*k*a by ring]
    exact big (by unfold R scale; omega)
  rw [show 64*a*(2*J+1)*(2*H+1)^2*k*W = 64*(2*J+1)*(2*H+1)^2*k*a*W by ring]
  exact huge (by unfold R scale; omega)
end Parameters
end
end Liouville.Tower
