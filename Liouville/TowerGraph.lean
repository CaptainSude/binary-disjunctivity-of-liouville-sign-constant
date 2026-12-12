import Liouville.TowerEdge
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {P : Subgroup (ℝ → G)} {s p q : ℕ}

variable {V I : Type}

structure Cluster (P : Subgroup (ℝ → G)) (Γ : Subgroup G) (M r : ℕ) (X : ℝ → G) where
  index : Type
  inhabited : Nonempty index
  s : index → ℕ
  path : index → ℝ → G
  left : index → ℝ → G
  right : index → ℝ → G
  positive : ∀ i, 0 < s i
  coprime : ∀ i, (s i).Coprime r
  rational : ∀ i, right i ∈ valid P Γ M
  link : ∀ i, scale (s i) X = left i * scale r (path i) * right i
  related : ∀ i j, ∃ L T : ℝ → G, T ∈ level Γ M ∧
    scale (s j) (path i) = L * scale (s i) (path j) * T ∧
    Rigid Γ (scale (s i) (scale (s j) X))
      (scale (s j) (left i) * scale r L * (scale (s i) (left j))⁻¹)

def Edge (P : Subgroup (ℝ → G)) (Γ : Subgroup G) (M p q : ℕ) (e X Y : ℝ → G) :=
  0 < p ∧ 0 < q ∧ ∃ γ ∈ valid P Γ M, scale q X = e * scale p Y * γ

def Copy {X Y : ℝ → G} (A : Cluster P Γ M r X) (B : Cluster P Γ M r Y)
    (p q : ℕ) (e : ℝ → G) :=
  ∃ (i : A.index) (j : B.index), A.s i = B.s j ∧
    ∃ L Z : ℝ → G, Z ∈ level Γ M ∧ scale q (A.path i) = L * scale p (B.path j) * Z ∧
      Rigid Γ (scale (A.s i) (scale q X))
        (scale q (A.left i) * scale r L * (scale p (B.left j))⁻¹ * (scale (A.s i) e)⁻¹)

theorem lift_graph (H : System P Γ) (hm : 0 < M) (hr : 0 < r)
    (X : V → ℝ → G) (A : ∀ x, Cluster P Γ M r (X x))
    (src dst : I → V) (p q : I → ℕ) (e : I → ℝ → G)
    (edges : ∀ i, Edge P Γ M (p i) (q i) (e i) (X (src i)) (X (dst i)))
    (copies : ∀ i, Copy (A (src i)) (A (dst i)) (p i) (q i) (e i)) :
    ∃ θ : V → ℝ → G, (∀ x, θ x ∈ valid P Γ M) ∧
      ∀ i, Edge P Γ (M*r) (p i) (q i) (e i)
        (X (src i)*θ (src i)) (X (dst i)*θ (dst i)) := by
  choose θ ht h using fun x => @simultaneous _ _ _ _ _ _ H hm hr (A x).index (A x).inhabited
    (X x) (A x).s (A x).path (A x).left (A x).right (A x).positive (A x).coprime
    (A x).rational (A x).link (A x).related
  refine ⟨θ,ht,fun i => ?_⟩
  obtain ⟨hp,hq,γ,hγ,hedge⟩ := edges i
  obtain ⟨j,k,hjk,L,Z,hZ,hcopy,hu⟩ := copies i
  obtain ⟨hR,hx⟩ := h (src i) j
  obtain ⟨hT,hy⟩ := h (dst i) k
  rw [← hjk] at hy hT
  exact ⟨hp,hq,preserve H hm hr ((A _).positive j) ((A _).coprime j) hp hq hedge hx hy
    hcopy hR hT (ht _) (ht _) hγ hZ hu⟩
end
end Liouville.Tower
