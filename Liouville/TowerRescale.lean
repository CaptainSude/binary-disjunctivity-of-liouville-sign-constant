import Liouville.TowerScenario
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


namespace Scenario.Output
variable {B : Scenario D P Γ} (Z : B.Output)

theorem positive : 0 < Z.M :=
  (pow_pos B.positive.2.2.1 _).trans_le Z.fine

def path (v : ℝ) :=
  scale (1/(Z.M:ℝ)) (D.path v*Z.η v)

theorem polynomial {v : ℝ} (h : D.path v ∈ P) : Z.path v ∈ P :=
  B.sys.closed _ (P.mul_mem h (Z.integral v).1) _ (by have := Z.positive; positivity)

theorem integer (v : ℝ) (z : ℤ) :
    (D.path v z)⁻¹ * Z.path v (Z.M*z) ∈ Γ := by
  have he : 1/(Z.M:ℝ)*(Z.M*z) = (z:ℝ) := by
    have := Z.positive
    field_simp
  change _ * ((D.path v*Z.η v) (1/(Z.M:ℝ)*(Z.M*z))) ∈ Γ
  rw [he,Pi.mul_apply,inv_mul_cancel_left]
  have hz := (Z.integral v).2 z
  simpa using hz

theorem rescale {i : I} (hi : i ∈ Z.retained) :
    Edge P Γ 1 (D.p i) (D.q i) (scale (1/(Z.M:ℝ)) (D.left i))
      (Z.path (D.src i)) (Z.path (D.dst i)) := by
  obtain ⟨hp,hq,γ,hγ,hg⟩ := Z.edges _ hi
  refine ⟨hp,hq,scale (1/(Z.M:ℝ)) γ,⟨B.sys.closed _ hγ.1 _ (by
    have := Z.positive; positivity),?_⟩,?_⟩
  · intro z
    change γ (1/(Z.M:ℝ)*(1/((1:ℕ):ℝ)*(z:ℝ))) ∈ Γ
    simpa using hγ.2 z
  unfold path
  rw [swap (D.q i),swap (D.p i),hg,map_mul,map_mul]

theorem error {i : I} {L : ℝ} {test : G → Prop}
    (he : ∀ s : ℝ, |D.q i*s/L-D.src i| ≤ 1 → test (D.left i s))
    (t : ℝ) (ht : |D.q i*t/(Z.M*L)-D.src i| ≤ 1) :
    test (scale (1/(Z.M:ℝ)) (D.left i) t) := by
  apply he
  rwa [show (D.q i:ℝ)*(1/(Z.M:ℝ)*t)/L = D.q i*t/(Z.M*L) by
    rw [← div_div]; ring]
end Scenario.Output
end
end Liouville.Tower
