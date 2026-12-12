import Liouville.ReplicateSchedule
import Liouville.TowerDiscard
namespace Liouville.Tower.Schedule
open Finset Replicate ClusterPack
open scoped Classical
noncomputable section
variable {V I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network V I G} {X : State D P Γ} {J u n m C K r : ℕ}
  {U Pr : Finset ℕ}
variable (A : Schedule X Pr J u n m)

variable {a d z : ℕ} {E : Finset (V × ℕ)}

private theorem combine {p v w j b : ℕ}
    (hn : 32*a*j*p ≤ n*w) (he : 8*a*b ≤ v*w*p^2)
    (hm₁ : 32*a*j*C*K ≤ m) (hm₂ : 64*a*j*C^2*K*p ≤ m^2) :
    2*a*(m^2*(4*j*v*p^3 + n*b) + n*w*(j*(4*m*(C*K*v*p^2) + 8*(C^2*K*v*p^3)))) ≤
      n*m^2*w*(v*p^2) := by
  linarith only [Nat.mul_le_mul_left (m^2*v*p^2) hn, Nat.mul_le_mul_left (m^2*n) he,
    Nat.mul_le_mul_left (n*m*w*v*p^2) hm₁,Nat.mul_le_mul_left (n*w*v*p^2) hm₂]

/-- Each of the four sources of deletion consumes at most one quarter of
the permitted loss after averaging and symmetrizing. -/
theorem loss (H : A.Laws C K) (_hU : U ⊆ Pr) (hr : Pr.card ≤ d*U.card)
    (hp : 0 < Pr.card) (hm : 0 < m) (hn : 32*a*(2*J+1)*d ≤ n)
    (he : 8*a*d*E.card ≤ X.A.verts.card*Pr.card)
    (hm₁ : 32*a*(2*J+1)*C*K ≤ m) (hm₂ : 64*a*(2*J+1)*C^2*K*Pr.card ≤ m^2)
    (h : n*m^2*U.card*z ≤ 2*budget U J X.A.verts Pr m C K n (removed X E)) :
    a*z ≤ X.A.verts.card*Pr.card^2 := by
  have hd : 0 < d := Nat.pos_of_mul_pos_right (hp.trans_le hr)
  have hu : 0 < U.card := Nat.pos_of_mul_pos_left (hp.trans_le hr)
  have hn' : 32*a*(2*J+1)*Pr.card ≤ n*U.card := by
    apply (Nat.mul_le_mul_left _ hr).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hn
  have he' : 8*a*E.card ≤ X.A.verts.card*U.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [he,Nat.mul_le_mul_left X.A.verts.card hr]
  have hb : 8*a*(∑ r ∈ U, (removed X E r).card) ≤ X.A.verts.card*U.card*Pr.card^2 := by
    apply (Nat.mul_le_mul_left _ (removed_bound E U A.ordered H.dst H.src H.mem)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ he'
  have hc := combine hn' hb hm₁ hm₂
  unfold budget listCost at h
  rw [card_range] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n*m^2*U.card from
    Nat.mul_pos (Nat.mul_pos A.positive (pow_pos hm _)) hu)
  linarith only [Nat.mul_le_mul_left a h,hc]
end
end Liouville.Tower.Schedule
