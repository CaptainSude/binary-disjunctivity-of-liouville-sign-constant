import Liouville.TowerPlan
namespace Liouville.Tower
open Schedule
noncomputable section
variable {W J d k H a B u n : ℕ}

def levelSize (J u n j : ℕ) := u*(2*n)^(2*J+1-j)

/-- Numeric choices shared by the seed, covering and replication steps.
The integer W is the number of primes in the band. -/
structure Parameters (W J d k H a B u n : ℕ) : Prop where
  up : 0 < u
  np : 0 < n
  safe : (2*B+1)*(2*H+1) < u
  room : 2*k*(W*(2*(2*H)+1)) ≤ u^2
  decrease : ∀ j ≤ 2*J, n * max u (2*levelSize J u n (j+1)) ≤ levelSize J u n j
  lower : ∀ j ≤ 2*J+1, u ≤ levelSize J u n j
  primes : 2*(18*d)*(4*(2*(18*d))*k) ≤ W
  threshold : ClusterPack.cost (2*(18*d)) k * levelSize J u n 0 ≤ W
  root_room : 48*k*(W*(2*(2*H)+1))*rootCost d k*vertexCost d k ≤ u^2
  cut_room : 32*a*(2*rootCost d k)*k*(W*(2*(2*H)+1)) ≤ u^2
  relative : 32*a*(2*J+1)*(2*rootCost d k) ≤ n
  clique : 2*k ≤ u
  rows : 32*a*(2*J+1)*(2*H+1)*k ≤ u
  pairs : 64*a*(2*J+1)*(2*H+1)^2*k*W ≤ u^2

namespace Parameters

theorem lower_of_pos (hn : 0 < n) (j : ℕ) : u ≤ levelSize J u n j :=
  Nat.le_mul_of_pos_right _ (pow_pos (by positivity : 0 < 2*n) _)

theorem step (hn : 0 < n) (j : ℕ) (hj : j ≤ 2*J) :
    n * max u (2*levelSize J u n (j+1)) ≤ levelSize J u n j := by
  have hh : u ≤ 2*levelSize J u n (j+1) := by
    have ht := lower_of_pos (J:=J) (u:=u) hn (j+1)
    omega
  rw [max_eq_right hh]
  unfold levelSize
  rw [show 2*J+1-j = (2*J+1-(j+1))+1 by omega,pow_succ]
  exact le_of_eq (by ring)

/-- Required sizes are at most a constant times a, or a constant times
aW for the quadratic conditions. -/
def scale (J d k H B : ℕ) :=
  1 + (2*B+1)*(2*H+1) + 2*k*(2*(2*H)+1) + 2*(18*d)*(4*(2*(18*d))*k) +
  48*k*(2*(2*H)+1)*rootCost d k*vertexCost d k +
  32*(2*rootCost d k)*k*(2*(2*H)+1) + 2*k + 32*(2*J+1)*(2*H+1)*k +
  64*(2*J+1)*(2*H+1)^2*k

theorem scale_pos : 0 < scale J d k H B := by unfold scale; positivity
end Parameters
end
end Liouville.Tower
