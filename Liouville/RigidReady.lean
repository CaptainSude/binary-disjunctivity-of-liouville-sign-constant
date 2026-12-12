import Liouville.RigidThin

namespace Liouville.Tower.Priming
open Finset
noncomputable section
variable {G V I : Type} [Group G] {Γ : Subgroup G} {m z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r : ℕ} {L : ℝ} {D : Network V I G}
  {R : Layer Γ m z} {c : V → ℝ} {Q : Finset ℕ} {bad : V → Finset ℕ}

def Copies (X : State D P Γ) (W : Part D)
    (Y : ∀ v : ↥W.verts, Links R c L d B Q bad X r v.val) :=
  ∀ i : ↥W.links,
    let f := Y (W.source i)
    let g := Y (W.target i)
    let p := D.p i.val
    let q := D.q i.val
    ∃ (j : f.index) (k : g.index), f.s j = g.s k ∧
      ∃ F Z : ℝ → G, Z ∈ level Γ X.M ∧
        scale q (f.path j) = F * scale p (g.path k) * Z ∧
        R.Small d (f.s j*q) B (c (D.src i.val)) L
          (scale q (f.left j) * scale r F * (scale p (g.left k))⁻¹ *
            (scale (f.s j) (D.left i.val))⁻¹)

theorem ready_clean (ho : Ordered D Q) (hp : ∀ p ∈ Q, Nat.Prime p)
    (hl : ∀ p ∈ Q, ∀ q ∈ Q, p*q ≤ A) (hs : Room A B d L)
    (hg : ∀ v, R.Horizontal d (D.path v)) (hx : ∀ v, R.Excludes d B (c v) L (D.path v)) :
    ∃ bad : V → Finset ℕ, (∀ v, bad v ⊆ Q ∧ (bad v).card ≤ (2*B+1)^m*z) ∧
      D.edges.card ≤ (clean D bad).links.card + 2*D.vertices.card*Q.card*((2*B+1)^m*z) ∧
      ∀ (X : State D P Γ) (W : Part D) (r : ℕ)
        (Y : ∀ v : ↥W.verts, Links R c L d B Q bad X r v.val),
        W.links ⊆ (clean D bad).links → Copies X W Y → Ready X W r := by
  obtain ⟨bad,hb,he⟩ := ready_from_links (P:=P) (D:=D) hp hl hs hg hx
  refine ⟨bad,hb,clean_cost ho (fun v => (hb v).2),fun X W r Y hw hy => he X W r Y ?_⟩
  intro i
  have hq := ho.second _ (W.esub i.property)
  have hn := (mem_filter.mp (hw i.property)).2.1
  exact ⟨mem_sdiff.mpr ⟨hq,hn⟩,hy i⟩

end
end Liouville.Tower.Priming
