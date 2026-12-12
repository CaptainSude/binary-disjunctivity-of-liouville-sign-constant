import Liouville.TowerCover
import Liouville.ClusterPackLinks
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ W K c p : ℝ} {Y : ℕ} {L T : ℕ}
variable {D : Network ℝ I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {X : State D P Γ} {u : ℕ}
open ClusterPack Replicate
variable {n m : ℕ} {Pr : Finset ℕ}


/-- Parameters and local tests for one application of the lifting procedure.
The exceptional set, anchor and surviving edges are outputs. -/
structure Plan (X : State D P Γ) (Pr : Finset ℕ) (Y J : ℕ) (β τ K : ℝ) where
  d : ℕ
  k : ℕ
  C : ℕ
  h : ℕ
  t : ℕ
  N : ℕ
  a : ℕ
  u : ℕ
  n : ℕ
  m : ℕ
  A : Schedule X Pr J u n m
  laws : A.Laws C h
  initial : ClusterPack.Closure k X.A.incident (A.R 0)
  terminal : ∃ i l, Nonempty (A.Terminal i l t N)
  dp : 0 < d
  ap : 0 < a
  mp : 0 < m
  allowance : 16 ≤ a*τ*β
  seed : 2*K ≤ d*τ^2
  frequent : β*(6*(Schedule.vertexCost d k:ℝ)) ≤ 1
  primes : 2*(18*d)*(4*(2*(18*d))*k) ≤ Pr.card
  threshold : ClusterPack.cost (2*(18*d)) k * A.θ 0 ≤ Pr.card
  root_room : 48*t*N*Schedule.rootCost d k*Schedule.vertexCost d k ≤ u^2
  cut_room : 32*a*(2*Schedule.rootCost d k)*t*N ≤ u^2
  relative : 32*a*(2*J+1)*(2*Schedule.rootCost d k) ≤ n
  clique : 2*h ≤ m
  rows : 32*a*(2*J+1)*C*h ≤ m
  pairs : 64*a*(2*J+1)*C^2*h*Pr.card ≤ m^2

namespace Plan
variable (B : Plan X Pr Y J β τ K)
theorem exceptions {E : Finset Point} (hu : 0 < B.u)
    (hv : X.A.verts.card ≤ 3*Y)
    (he : B.u^2*E.card ≤ 4*B.t*B.N*(X.A.verts.card*Pr.card)) :
    E.card * (4*Schedule.rootCost B.d B.k*Schedule.vertexCost B.d B.k) ≤ Pr.card*Y := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B.u^2 by positivity)
  let R := Schedule.rootCost B.d B.k
  let S := Schedule.vertexCost B.d B.k
  have h : 48*B.t*B.N*R*S ≤ B.u^2 := B.root_room
  change B.u^2*(E.card*(4*R*S)) ≤ _
  linarith only [Nat.mul_le_mul_right (4*R*S) he, Nat.mul_le_mul_right (Pr.card*Y) h,
    Nat.mul_le_mul_left (16*B.t*B.N*R*S*Pr.card) hv]
end Plan
end
end Liouville.Tower
