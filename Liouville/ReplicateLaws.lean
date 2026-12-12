import Liouville.ReplicateTargets
import Liouville.TowerSchedule
namespace Liouville.Tower.Schedule
open Finset Replicate ClusterPack
open scoped Classical
noncomputable section
variable {V I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network V I G} {X : State D P Γ} {J u n m C K r : ℕ}
  {U Pr : Finset ℕ}
variable (A : Schedule X Pr J u n m)

def budget (U : Finset ℕ) (J : ℕ) (V₀ : Finset V) (Pr : Finset ℕ) (m C K n : ℕ)
    (bad : ℕ → Finset (I × Bool)) :=
  m^2*(4*(2*J+1)*V₀.card*Pr.card^3 + n*(∑ r ∈ U, (bad r).card)) +
  n*U.card*listCost (range (2*J+1)) V₀ Pr m C K

/-- Local input for the two closure steps on each level of a schedule.
The intermediate relation T arises from rectangles and the subsequent
common-neighbour closure gives the next source relation. -/
structure Laws (A : Schedule X Pr J u n m) (C K : ℕ) where
  T : ℕ → V × ℕ → V × ℕ → Prop
  dist : ℕ → V × ℕ → V × ℕ → Prop
  src : SrcUnique X.A
  dst : Unique X.A
  mem : ∀ i ∈ X.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr
  diag : ∀ j ≤ 2*J, ∀ z ∈ X.A.verts ×ˢ Pr, A.S j z z
  sep : ∀ j ≤ 2*J, ∀ y ∈ X.A.verts, ∀ a ∈ Pr, ∀ b ∈ Pr,
    (X.A.verts.filter fun z => dist j (y,a) (z,b)).card ≤ C
  disp : ∀ j ≤ 2*J, ∀ z ∈ X.A.verts ×ˢ Pr, ∀ w ∈ X.A.verts ×ˢ Pr, ∀ p ∈ Pr,
    rectangle (both X.A) (A.S j) z w p → dist j z w
  rect : ∀ j ≤ 2*J, ∀ z ∈ X.A.verts ×ˢ Pr, ∀ w ∈ X.A.verts ×ˢ Pr, ∀ L ⊆ Pr, K < L.card →
    (∀ p ∈ L, rectangle (both X.A) (A.S j) z w p) → T j z w
  chain : ∀ j ≤ 2*J, Close K (T j) (A.R (j+1))

theorem pick_clique (H : Laws A C K) {j : ℕ} (hj : j ≤ 2*J)
    {z : V × ℕ} (hz : z ∈ X.A.verts ×ˢ Pr) :
    Clique (A.S j) ((A.beds j).pick z) := by
  rcases ((A.beds j).cl z hz).2 with hc|hc
  · exact hc
  rw [hc]
  simpa [Clique] using H.diag _ hj _ hz

theorem frame (H : Laws A C K) (hr : r ∈ Pr) (j : ℕ) (hj : j ≤ 2*J) :
    ∃ F : Frame (both X.A).links X.A.verts Pr r (A.img j r)
        (H.T j) (H.dist j) C K, F.dst = (oriented D).dst :=
  make_frame (unique_both A.ordered H.dst H.src) hr (both_primes H.mem)
    (fun _ hx => (A.beds j).has _ (mem_product.mpr ⟨hx,hr⟩))
    (fun _ hx => A.pick_clique H hj (mem_product.mpr ⟨hx,hr⟩))
    (H.sep j hj) (H.disp j hj) (H.rect j hj)
end
end Liouville.Tower.Schedule
