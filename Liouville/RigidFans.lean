import Liouville.RigidTests

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G V I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K C J u n m : ℕ} {L : ℝ} {D : Network V I G} {X : State D P Γ}
  {R : Layer Γ h z} {c : V → ℝ} {Q : Finset ℕ} {bad : V → Finset ℕ}
  {E : Finset (V × ℕ)} {W : V × ℕ → V × ℕ → Prop}

theorem fans (A₀ : Schedule X Q J u n m)
    (hc : Uniform A₀ E W C r) (ht : Tests R c L d B Q D bad)
    (hQ : ∀ i ∈ X.A.links, D.q i ∈ Q) (he : X.A.links ⊆ (clean D bad).links)
    (F : Patterns X R c L d B W r) (hp : ∀ p ∈ Q, Nat.Prime p) (hr : r ∈ Q)
    (hu : (2*K+1)*C < u) (hb : ∀ v, (bad v).card ≤ K) :
    ∃ H : Fans X r u, ∀ x ∈ X.A.verts, (x,r) ∉ E → A₀.pool r x ⊆ H.pool x := by
  have hq (x : V) (w : V × ℕ) (hw : w ∈ pool A₀ E r x) : w.2 ∈ Q :=
    (mem_product.mp (pool_mem A₀ hw).2.2.2).2
  have hx (x : V) (w : V × ℕ) (hw : w ∈ pool A₀ E r x) : x ∈ X.A.verts :=
    (mem_product.mp (through_mem (pool_mem A₀ hw).2.1).2).1
  let H : Fans X r u :=
    { pool := pool A₀ E r
      safe := safe Q bad r
      few := fun x y => few x y (hc.bound x) (hq x) hb hu
      good := fun _ _ h => h.good hp hr
      E := fun x => F.left (x,r)
      γ := fun x => F.right (x,r)
      link := fun _ _ hw _ => F.link _ _ (hc.at_root hw)
      triangle := by
        intro x a ha hs b hb hq
        have hab := hc.connected ha hb
        have hw := F.triangle _ _ _ (hc.at_root ha) (hc.at_root hb) hab
        obtain ⟨h₁,h₂⟩ := F.link _ _ hab
        exact ⟨_,_,h₁.2,h₂,ht.rigid X x (hx x a ha) hs.1 hq.1 hw⟩
      square := by
        intro i hi j hj h s ha hb hs _
        have hq : D.q i ∈ Q \ bad (D.src i) := by
          have hD := (mem_filter.mp (he hi)).2.1
          exact mem_sdiff.mpr ⟨hQ i hi,hD⟩
        exact ht.rigid X _ (X.A.endpoints _ hi).1 hs.1 hq
          (F.square i hi j hj h s (hc.at_root ha) (hc.at_root hb)) }
  exact ⟨H,fun x _ hx => covered A₀ x hx⟩

end
end Liouville.Tower.Priming
