import Liouville.TowerMove
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}

theorem tower (H : System P Γ)
    (edges : ∀ i ∈ D.edges, Edge P Γ 1 (D.p i) (D.q i) (D.left i)
      (D.path (D.src i)) (D.path (D.dst i)))
    (hy : 0 < Y) (hl : 0 < L) (ht : 0 < T) (hk : 0 < K)
    (hc : 0 < c) (hτ : 0 < τ) (he : 0 ≤ ξ)
    (hs : 4*(T:ℝ)*ξ ≤ 1) (hm : 2*K*τ ≤ c)
    (hd : τ ≤ D.full.density W) (hi : 2*c*D.full.mass Y ≤ D.full.density W^2)
    (expansion : ∀ A : Part D, A.density W ≤ K*A.mass Y + τ/4)
    (step : ∀ X : State D P Γ, τ ≤ X.A.density W → Move X L ξ W) :
    ∃ (B : Part D) (M : ℕ) (η : V → ℝ → G),
      L^T ≤ M ∧ τ ≤ B.density W ∧ τ ≤ 2*K*B.mass Y ∧
      (∀ v, η v ∈ valid P Γ 1) ∧
      ∀ i ∈ B.links, Edge P Γ M (D.p i) (D.q i) (D.left i)
        (D.path (D.src i)*η (D.src i)) (D.path (D.dst i)*η (D.dst i)) := by
  let R : Iteration (State D P Γ) T L c K τ ξ :=
    { rank := fun x => x.A.verts.card
      mass := fun x => x.A.mass Y
      density := fun x => x.A.density W
      modulus := State.M
      weight := fun _ => by unfold Part.mass; positivity
      expansion := fun x => expansion x.A
      step := by
        intro x hx
        obtain ⟨B,hb,hs,h⟩ := step x hx
        have hv : B.mass Y ≤ x.A.mass Y :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hb)) hy.le
        rcases h with ⟨r,hr,ha,hu⟩|⟨hn,hf⟩
        · obtain ⟨z,hz,hz'⟩ := ha.advance H (hl.trans_le hr) hs
          refine ⟨z,by rwa [hz],Or.inl ⟨?_,by rwa [hz]⟩⟩
          rw [hz',mul_comm]
          exact Nat.mul_le_mul_left _ hr
        refine ⟨x.trim B hs,hv,Or.inr ⟨hn,le_rfl,?_⟩⟩
        rcases hf with hu|⟨h₁,h₂⟩
        · exact Or.inl hu
        refine Or.inr ⟨?_,h₂⟩
        change 2*((B.verts.card:ℝ)/Y) ≤ (x.A.verts.card:ℝ)/Y
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h₁) hy.le
      cost := hs
      margin := hm
      length := ht
      capital := hc
      constant_pos := hk
      loss := he
      floor_pos := hτ }
  obtain ⟨z,hz,ha,hb⟩ := R.finish (D.initial edges) hd le_rfl hi
  exact ⟨z.A,z.M,z.η,hb,hz,ha,z.adjusted,z.good⟩
end
end Liouville.Tower
