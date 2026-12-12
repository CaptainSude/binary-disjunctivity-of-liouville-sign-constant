import Liouville.RigidFans
import Liouville.TowerCover

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G V I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K C J u n m : ℕ} {L : ℝ} {D : Network V I G} {X : State D P Γ}
  {R : Layer Γ h z} {c : V → ℝ} {Q : Finset ℕ} {bad : V → Finset ℕ}
  {E : Finset (V × ℕ)} {W : V × ℕ → V × ℕ → Prop}

theorem realize (A₀ : Schedule X Q J u n m)
    (ht : Tests R c L d B Q D bad)
    (hQ : ∀ i ∈ X.A.links, D.q i ∈ Q) (he : X.A.links ⊆ (clean D bad).links)
    (hp : ∀ p ∈ Q, Nat.Prime p) (hu : (2*K+1)*C < u) (hb : ∀ v, (bad v).card ≤ K)
    (hm : ∀ r ∈ Q, ∀ x ∈ X.A.verts, Clique W (A₀.pool r x) → Multiplicity (A₀.pool r x) C)
    (F : ∀ r ∈ Q, Patterns X R c L d B W r) :
    ∀ r ∈ Q, ∃ H : Fans X r u, ∀ x ∈ X.A.verts,
      Clique W (A₀.pool r x) → A₀.pool r x ⊆ H.pool x := by
  intro r hr
  let E := (X.A.verts ×ˢ Q).filter (fun a => ¬ Clique W (A₀.pool a.2 a.1))
  have hc : Uniform A₀ E W C r := by
    intro x hx
    by_cases ha : x ∈ X.A.verts
    · have h : Clique W (A₀.pool r x) :=
        by_contra fun hn => hx (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hr⟩,hn⟩)
      exact ⟨h,hm r hr x ha h⟩
    have hempty : A₀.pool r x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact ha (mem_product.mp (through_mem (through_mem hw).1).2).1
    simp [hempty,Clique,Multiplicity]
  obtain ⟨H,hH⟩ := fans A₀ hc ht hQ he (F r hr) hp hr hu hb
  exact ⟨H,fun x hx h => hH x hx (fun h' => (mem_filter.mp h').2 h)⟩

end
end Liouville.Tower.Priming
