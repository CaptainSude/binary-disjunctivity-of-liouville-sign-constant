import Liouville.TowerCut
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}

theorem dense_tower (H : System P Γ)
    (edges : ∀ i ∈ D.edges, Edge P Γ 1 (D.p i) (D.q i) (D.left i)
      (D.path (D.src i)) (D.path (D.dst i)))
    (hy : 0 < Y) (hw : 0 < W) (hl : 0 < L) (ht : 0 < T) (hk : 0 < K)
    (hc : 0 < c) (hτ : 0 < τ) (he : 0 ≤ ξ)
    (hs : 4*(T:ℝ)*ξ ≤ 1) (hm : 2*K*τ ≤ c)
    (hd : τ ≤ D.full.density W) (hi : 2*c*D.full.mass Y ≤ D.full.density W^2)
    (expansion : ∀ A : Part D, A.density W ≤ K*A.mass Y + τ/4)
    (step : ∀ X : State D P Γ, τ ≤ X.A.density W → Alternative X L ξ W) :
    ∃ (M : ℕ) (η : V → ℝ → G) (E : Finset I),
      L^T ≤ M ∧ E ⊆ D.edges ∧ τ^2/(2*K)*Y*W ≤ E.card ∧
      (∀ v, η v ∈ valid P Γ 1) ∧
      ∀ i ∈ E, Edge P Γ M (D.p i) (D.q i) (D.left i)
        (D.path (D.src i)*η (D.src i)) (D.path (D.dst i)*η (D.dst i)) := by
  obtain ⟨B,M,η,hM,hB,ha,hη,hg⟩ := tower H edges hy hl ht hk hc hτ he hs hm hd hi
    expansion (fun x hx => (step x hx).move hw)
  refine ⟨M,η,B.links,hM,B.esub,?_,hη,hg⟩
  rw [Part.mass,← mul_div_assoc,le_div_iff₀ hy] at ha
  have hb : 0 < B.verts.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at ha
    exact (not_lt_of_ge ha) (mul_pos hτ hy)
  rw [Part.count (card_pos.mp hb) hw]
  apply le_trans _ (mul_le_mul_of_nonneg_right hB (by positivity))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ τ*W by positivity)]
end
end Liouville.Tower
