import Liouville.RigidPairs
import Liouville.TowerState

namespace Liouville.Tower.Priming
open Finset
noncomputable section
variable {G V I : Type} [Group G] {Γ : Subgroup G} {m z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r : ℕ} {L : ℝ} {D : Network V I G}
  {R : Layer Γ m z} {c : V → ℝ} {Q : Finset ℕ} {bad : V → Finset ℕ}

structure Links (R : Layer Γ m z) (c : V → ℝ) (L : ℝ) (d B : ℕ)
    (Q : Finset ℕ) (bad : V → Finset ℕ) (X : State D P Γ) (r : ℕ) (v : V) where
  index : Type
  inhabited : Nonempty index
  s : index → ℕ
  path : index → ℝ → G
  left : index → ℝ → G
  right : index → ℝ → G
  safe : ∀ i, s i ∈ Q \ bad v
  coprime : ∀ i, (s i).Coprime r
  rational : ∀ i, right i ∈ valid P Γ X.M
  link : ∀ i, scale (s i) (X.current v) = left i * scale r (path i) * right i
  related : ∀ i j, ∃ F T : ℝ → G, T ∈ level Γ X.M ∧
    scale (s j) (path i) = F * scale (s i) (path j) * T ∧
    R.Small d (s i*s j) B (c v) L
      (scale (s j) (left i) * scale r F * (scale (s i) (left j))⁻¹)

def Match (X : State D P Γ) (W : Part D)
    (Y : ∀ v : ↥W.verts, Links R c L d B Q bad X r v.val) :=
  ∀ i : ↥W.links,
    let f := Y (W.source i)
    let g := Y (W.target i)
    let p := D.p i.val
    let q := D.q i.val
    q ∈ Q \ bad (D.src i.val) ∧ ∃ (j : f.index) (k : g.index), f.s j = g.s k ∧
      ∃ F Z : ℝ → G, Z ∈ level Γ X.M ∧
        scale q (f.path j) = F * scale p (g.path k) * Z ∧
        R.Small d (f.s j*q) B (c (D.src i.val)) L
          (scale q (f.left j) * scale r F * (scale p (g.left k))⁻¹ *
            (scale (f.s j) (D.left i.val))⁻¹)

theorem ready_from_links (hp : ∀ p ∈ Q, Nat.Prime p)
    (hl : ∀ p ∈ Q, ∀ q ∈ Q, p*q ≤ A) (hs : Room A B d L)
    (hg : ∀ v, R.Horizontal d (D.path v)) (hx : ∀ v, R.Excludes d B (c v) L (D.path v)) :
    ∃ bad : V → Finset ℕ, (∀ v, bad v ⊆ Q ∧ (bad v).card ≤ (2*B+1)^m*z) ∧
      ∀ (X : State D P Γ) (W : Part D) (r : ℕ)
        (Y : ∀ v : ↥W.verts, Links R c L d B Q bad X r v.val),
        Match X W Y → Ready X W r := by
  choose bad hb hc hn using fun v => R.pairs Q hp hl hs (hg v) (hx v)
  refine ⟨bad,fun v => ⟨hb v,hc v⟩,?_⟩
  intro X W r Y hm
  have he (v : V) : X.η v ∈ lattice Γ 1 := level_one one_pos (X.adjusted v).2
  let F (v : ↥W.verts) : Cluster P Γ X.M r (X.current v.val) :=
    { index := (Y v).index
      inhabited := (Y v).inhabited
      s := (Y v).s
      path := (Y v).path
      left := (Y v).left
      right := (Y v).right
      positive := fun i => (hp _ (mem_sdiff.mp ((Y v).safe i)).1).pos
      coprime := (Y v).coprime
      rational := (Y v).rational
      link := (Y v).link
      related := by
        intro i j
        obtain ⟨E,T,ht,hw,hu⟩ := (Y v).related i j
        exact ⟨E,T,ht,hw,hn v.val _ ((Y v).safe i) _ ((Y v).safe j) _ hu _ (he v.val)⟩ }
  refine ⟨F,fun i => ?_⟩
  obtain ⟨hq,j,k,hjk,E,Z,hz,hy,hu⟩ := hm i
  exact ⟨j,k,hjk,E,Z,hz,hy,hn _ _ ((Y (W.source i)).safe j) _ hq _ hu _ (he _)⟩
end
end Liouville.Tower.Priming
