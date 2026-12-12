import Liouville.TowerFans
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {X : State D P Γ} {u : ℕ}

namespace Fans
variable (F : Fans X r u)

theorem copy {i : I} (hi : i ∈ X.A.links) (he : Echo X F.pool u i)
    (hx : u ≤ (F.pool (D.src i)).card) (hy : u ≤ (F.pool (D.dst i)).card) :
    Copy (F.cluster _ hx) (F.cluster _ hy) (D.p i) (D.q i) (D.left i) := by
  obtain ⟨B,hB,hb,h⟩ := he
  obtain ⟨⟨y,s⟩,hz,hs,ht⟩ := F.select _ (D.src i) hB hb
  obtain ⟨j,hj,hp,hd,hw⟩ := h _ hz
  change D.dst j = y at hd
  subst y
  obtain ⟨_,_,Z,hZ,hg⟩ := X.good j hj
  rw [← hp.1,← hp.2] at hg
  exact ⟨⟨(D.src j,s),hw,ht⟩,⟨(D.dst j,s),hB hz,hs⟩,rfl,D.left j,Z,hZ.2,hg,
    F.square i hi j hj hp s hw (hB hz) ht hs⟩
end Fans

structure Walk (F : Fans X r u) (J : ℕ) where
  Q : Finset I
  large : ℕ → V → Prop
  covered : ∀ j ≤ 2*J, ∀ x ∈ X.A.verts, large j x → u ≤ (F.pool x).card
  forward : ∀ i ∈ X.A.links, i ∈ Q → ∀ j ≤ 2*J, large j (D.src i) →
    large (j+1) (D.dst i) ∧ Echo X F.pool u i
  backward : ∀ i ∈ X.A.links, i ∈ Q → ∀ j ≤ 2*J, large j (D.dst i) →
    large (j+1) (D.src i)

namespace Walk
variable {F : Fans X r u} (B : Walk F J)
def reached (k : ℕ) := X.A.verts.filter (fun v => ∃ j ≤ k, B.large j v)
def layers : Layers X.A J where
  Q := B.Q
  R := B.reached
  inside _ := filter_subset _ _
  nested := by
    intro a b hab x hx
    obtain ⟨h,j,hj,hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h,j,hj.trans hab,hl⟩
  adjacent := by
    intro i hi hq k hk
    obtain ⟨hx,hy⟩ := X.A.endpoints i hi
    constructor
    · intro h
      obtain ⟨j,hj,hl⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨hy,j+1,by omega,(B.forward i hi hq j (by omega) hl).1⟩
    intro h
    obtain ⟨j,hj,hl⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨hx,j+1,by omega,B.backward i hi hq j (by omega) hl⟩

theorem usable : Usable X B.layers r := by
  have hc (x : V) (hx : x ∈ B.layers.R (2*J)) : u ≤ (F.pool x).card := by
    obtain ⟨hv,j,hj,hl⟩ := mem_filter.mp hx
    exact B.covered j hj x hv hl
  refine ⟨fun x hx => F.cluster x (hc x hx),?_⟩
  intro i hi hq hx hy
  obtain ⟨j,hj,hl⟩ := (mem_filter.mp hx).2
  exact F.copy hi (B.forward i hi hq j hj hl).2 (hc _ hx) (hc _ hy)
end Walk
end
end Liouville.Tower
