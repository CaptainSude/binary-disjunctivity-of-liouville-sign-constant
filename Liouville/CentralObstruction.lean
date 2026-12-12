import Liouville.CentralSpeed
namespace Liouville.Collision
open Finset Filter Topology
noncomputable section

variable {b n : ℕ} {K M H : ℝ} {G : ℕ → Mesh}

theorem fixed_character {w : ℕ → Fin b → ℝ} (h : ∀ᶠ i in atTop, Slow (w i) M H) :
    ∃ m : Fin b → ℤ, m ≠ 0 ∧ (∀ j, |(m j:ℝ)| ≤ M) ∧
      ∃ᶠ i in atTop, |liftZ m ⬝ᵥ w i| ≤ H := by
  let F : Set (Fin b → ℤ) := {m | m ≠ 0 ∧ ∀ j, |(m j:ℝ)| ≤ M}
  have hf : F.Finite := by
    apply (Set.Finite.pi' (fun _ : Fin b => Set.finite_Icc (-⌈M⌉) ⌈M⌉)).subset
    intro m hm j
    have ha := abs_le.mp (hm.2 j)
    constructor
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_neg]
      linarith [Int.le_ceil M]
    exact Int.cast_le.mp (ha.2.trans (Int.le_ceil M))
  by_contra hn
  have he : ∀ᶠ i in atTop, ∀ m ∈ F, ¬ |liftZ m ⬝ᵥ w i| ≤ H := by
    apply hf.eventually_all.mpr
    intro m hm
    by_contra hu
    exact hn ⟨m,hm.1,hm.2,hu⟩
  obtain ⟨i,⟨m,hm,hb,hu⟩,hi⟩ := (h.and he).exists
  exact hi m ⟨hm,hb⟩ hu

structure Fields (G : ℕ → Mesh) (b n : ℕ) (K : ℝ) where
  nonneg : 0 ≤ K
  w : ∀ i, Fin (G i).V → Fin b → ℝ
  data : ∀ i v x, x ∈ (G i).S → Central (G i) v x b n K (w i v)

namespace Fields
variable (D : Fields G b n K)

def BoundedOn (i : ℕ) (s : Mesh.Selection (G i)) (m : Fin b → ℤ) (R B : ℝ) :=
  ∀ x, ∀ hx : x ∈ s.T, ∀ t u : ℝ, |t| ≤ R → |u| ≤ R →
    let a := (D.data i s.v x (s.inside hx)).a
    |liftZ m ⬝ᵥ a t - liftZ m ⬝ᵥ a u| ≤ B*|t-u|

def Obstruction :=
  ∃ (m : Fin b → ℤ) (τ : ℝ) (φ : ℕ → ℕ) (s : ∀ i, Mesh.Selection (G (φ i))),
    m ≠ 0 ∧ 0 < τ ∧ Tendsto φ atTop atTop ∧ (∀ i, (s i).dense τ) ∧
    ∀ R : ℝ, 1 ≤ R → ∃ B : ℝ, ∀ᶠ i in atTop, D.BoundedOn (φ i) (s i) m R B

theorem obstruction (hp : Mesh.Propagation G)
    (hf : Tendsto (fun i => (G i).mesh) atTop (𝓝 0)) : D.Obstruction := by
  obtain ⟨τ,N,s,hτ,hd,hu⟩ := hp
  obtain ⟨r,hr,hc⟩ := hu n
  obtain ⟨M,H,hs⟩ := uniform_speed b n r D.nonneg hτ
  let w := fun i => D.w (i+N) (s i).v
  have hv : ∀ᶠ i in atTop, Slow (w i) M H := by
    filter_upwards [hc 2 (by norm_num),(hf.comp (tendsto_add_atTop_nat N)).eventually
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with i hi hmesh
    have hn : (s i).T.Nonempty := by
      have ht := lt_trans (mul_pos hτ (G (i+N)).positive) (hd i).1
      exact card_pos.mp (Nat.cast_pos.mp ht)
    obtain ⟨x,hx⟩ := hn
    exact hs _ _ _ _ ((s i).inside hx) hmesh.le ((hd i).2 x hx) (hi x hx)
      (D.data _ _ _ ((s i).inside hx))
  obtain ⟨m,hm,hb,hl⟩ := fixed_character hv
  choose ψ hψ hslow using frequently_atTop.mp hl
  have ht : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  refine ⟨m,τ,fun i => ψ i+N,fun i => s (ψ i),hm,hτ,
    (tendsto_add_atTop_nat N).comp ht,fun i => hd (ψ i),?_⟩
  intro R hR
  refine ⟨b*(M*uniformCost r R K n)+H,?_⟩
  filter_upwards [ht.eventually (hc R hR)] with i hi
  intro x hx t u h₁ h₂
  exact (D.data _ _ x ((s (ψ i)).inside hx)).oscillation ((s (ψ i)).inside hx)
    D.nonneg (hi x hx) hb (hslow i) h₁ h₂

end Fields
end
end Liouville.Collision
