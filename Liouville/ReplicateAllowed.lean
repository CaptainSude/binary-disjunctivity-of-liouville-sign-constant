import Liouville.ReplicateLoss
import Liouville.TowerRecruit
namespace Liouville.Tower.Schedule
open Finset Replicate ClusterPack
open scoped Classical
noncomputable section
variable {V I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network V I G} {X : State D P Γ} {J u n m C K r : ℕ}
  {U Pr : Finset ℕ}
variable (A : Schedule X Pr J u n m)
variable {a d t N b Y : ℕ} {E : Finset (V × ℕ)}

theorem allowed (H : A.Laws C K) (hp : 0 < Pr.card) (hm : 0 < m)
    (hn : 32*a*(2*J+1)*d ≤ n) (hu : 0 < u) (hu₂ : 32*a*d*t*N ≤ u^2)
    (he : u^2*E.card ≤ 4*t*N*(X.A.verts.card*Pr.card))
    (hm₁ : 32*a*(2*J+1)*C*K ≤ m) (hm₂ : 64*a*(2*J+1)*C^2*K*Pr.card ≤ m^2) :
    A.Allowed E C K a d := by
  have hb : 8*a*d*E.card ≤ X.A.verts.card*Pr.card := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hu 2)
    linarith only [Nat.mul_le_mul_left (8*a*d) he,
      Nat.mul_le_mul_right (X.A.verts.card*Pr.card) hu₂]
  exact fun _ hU hr _ => A.loss H hU hr hp hm hn hb hm₁ hm₂

theorem exception_bound (hu : 0 < u) (hu₂ : 12*b*t*N ≤ u^2)
    (he : u^2*E.card ≤ 4*t*N*(X.A.verts.card*Pr.card))
    (hv : X.A.verts.card ≤ 3*Y) : E.card*b ≤ Pr.card*Y := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hu 2)
  linarith only [Nat.mul_le_mul_left b he, Nat.mul_le_mul_right (Pr.card*Y) hu₂,
    Nat.mul_le_mul_left (4*b*t*N*Pr.card) hv]
end
end Liouville.Tower.Schedule
