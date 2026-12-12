import Liouville.ClusterPackLinks
namespace Liouville.Tower
open Finset ClusterPack
noncomputable section

variable {V I G : Type} {D : Network V I G} {B : Part D}
  {d Y : ℕ} {τ ρ K W : ℝ} {Pr : Finset ℕ}

/-- A positive density against the expansion bound forces an absolute
number of links, uniformly over the current remaining vertex set. -/
theorem Growth.seed_count (h : Growth D Y W K τ ρ)
    (hy : 0 < Y) (hw : 0 < W) (hk : 0 < K) (ht : 0 < τ)
    (hd : τ ≤ B.density W)
    (hn : 2*K*(Pr.card:ℝ)^2 ≤ d*τ^2*W) :
    Y*Pr.card^2 ≤ d*B.links.card := by
  have h₁ : τ/2 ≤ K*(B.verts.card/Y) := by
    change τ/2 ≤ K*B.mass Y
    linarith only [hd,ht,h.inner B]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < Y)] at h₁
  have hB : B.verts.Nonempty := by
    apply card_pos.mp
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at h₁
    exact h₁.not_gt (by positivity)
  have h₂ : τ*(B.verts.card*W) ≤ B.links.card := by
    rw [Part.count hB hw]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  have hh : (Y:ℝ)*Pr.card^2 ≤ d*B.links.card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*K)
    linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg Y),
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (d:ℝ)*τ*W),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (d:ℝ)*K)]
  exact_mod_cast hh

theorem Growth.seed_count_sq (h : Growth D Y ((Pr.card:ℝ)^2) K τ ρ)
    (hy : 0 < Y) (hp : 0 < Pr.card) (hk : 0 < K) (ht : 0 < τ)
    (hd : τ ≤ B.density ((Pr.card:ℝ)^2))
    (hn : 2*K ≤ d*τ^2) :
    Y*Pr.card^2 ≤ d*B.links.card :=
  h.seed_count hy (by positivity) hk ht hd (mul_le_mul_of_nonneg_right hn (by positivity))

namespace Schedule
variable [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)} {p : ℝ}
  {D' : Network ℝ I G} {X : State D' P Γ} {J u n m k C L : ℕ}

/-- Starting vertices for the propagation argument, with link density
and graph growth as the counting inputs. -/
theorem start_growth (A : Schedule X Pr J u n m) (H : A.Laws C L) (E : Finset Point)
    (h : Window X.A.verts Pr p Y) (hS : Closure k X.A.incident (A.R 0))
    (hr : ∀ i ∈ X.A.links, |D'.p i*D'.src i - D'.q i*D'.dst i| ≤ p/10)
    (hd : 0 < d) (hn : 0 < Pr.card) (hy : 0 < Y)
    (hk : 2*(18*d)*(4*(2*(18*d))*k) ≤ Pr.card)
    (hg : Growth D' Y W K τ ρ) (hw : 0 < W) (hK : 0 < K) (ht : 0 < τ)
    (hA : τ ≤ X.A.density W) (hd' : 2*K*(Pr.card:ℝ)^2 ≤ d*τ^2*W)
    (hθ : cost (2*(18*d)) k * A.θ 0 ≤ Pr.card)
    (hexc : E.card * (4*rootCost d k*vertexCost d k) ≤ Pr.card * Y)
    {β : ℝ} (hβ : β*(6*(vertexCost d k:ℝ)) ≤ 1) :
    ∃ U ⊆ Pr, Pr.card ≤ 2*rootCost d k*U.card ∧
      ∀ r ∈ U, β*X.A.verts.card ≤ ((A.starts E r).card:ℝ) :=
  A.start_links H E h hS hr hd hn hy hk
    (hg.seed_count hy hw hK ht hA hd') hθ hexc hβ
end Schedule

end
end Liouville.Tower
