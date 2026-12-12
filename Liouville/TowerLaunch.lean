import Liouville.TowerPlan
import Liouville.ClusterPackGrowth
import Liouville.ReplicateAllowed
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


theorem Growth.margin (h : Growth D Y W K τ ρ)
    (hy : 0 < Y) (hw : 0 < W) (hk : 0 < K) (ht : 0 < τ) (hb : 0 < β)
    (hd : τ ≤ X.A.density W)
    (hρ : ρ ≤ τ^2/(32*K)*β*Y*W) :
    ρ ≤ τ/16 * (β*X.A.verts.card) * W := by
  have h₁ : τ/2 ≤ K*(X.A.verts.card/Y) := by
    change τ/2 ≤ K*X.A.mass Y
    linarith only [hd,ht,h.inner X.A]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < Y)] at h₁
  apply hρ.trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ τ*β*W by positivity)]

theorem Plan.launch (B : Plan X Pr Y J β τ K)
    (g : Growth D Y ((Pr.card:ℝ)^2) K τ ρ)
    (hy : 0 < Y) (hn : 0 < Pr.card) (hk : 0 < K) (ht : 0 < τ) (hb : 0 < β)
    (hd : τ ≤ X.A.density ((Pr.card:ℝ)^2))
    (hρ : ρ ≤ τ^2/(32*K)*β*Y*(Pr.card:ℝ)^2)
    (window : Window D.vertices Pr p Y) (hl : ∀ r ∈ Pr, L ≤ r)
    (near : ∀ i ∈ D.edges, |D.p i*D.src i - D.q i*D.dst i| ≤ p/10) :
    Passage X L J β ρ τ ((Pr.card:ℝ)^2) := by
  have hw : 0 < (Pr.card:ℝ)^2 := by positivity
  have w : Window X.A.verts Pr p Y :=
    ⟨window.positive,window.band,fun x hx => window.range _ (X.A.vsub hx),
      fun x hx y hy => window.separated _ (X.A.vsub hx) _ (X.A.vsub hy)⟩
  obtain ⟨i,l,⟨Z⟩⟩ := B.terminal
  obtain ⟨E,_,he,hF⟩ := B.A.terminal Z
  have hE := B.exceptions Z.positive (Schedule.vertex_count w hy) he
  have hs := g.seed_count hy hw hk ht hd (mul_le_mul_of_nonneg_right B.seed hw.le)
  have hu := B.A.start_links B.laws E w B.initial (fun j hj => near _ (X.A.esub hj))
    B.dp hn hy B.primes hs B.threshold hE B.frequent
  exact B.A.recruit B.laws B.clique B.ap B.allowance (g.margin hy hw hk ht hb hd hρ)
    hn hl E hF (B.A.allowed B.laws hn B.mp B.relative Z.positive B.cut_room he
      B.rows B.pairs) hu
end
end Liouville.Tower
