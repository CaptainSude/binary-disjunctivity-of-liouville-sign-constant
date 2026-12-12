import Liouville.TowerIteration
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}

structure Network (V I G : Type) where
  src : I → V
  dst : I → V
  p : I → ℕ
  q : I → ℕ
  left : I → ℝ → G
  path : V → ℝ → G
  vertices : Finset V
  edges : Finset I
  inside : ∀ i ∈ edges, src i ∈ vertices ∧ dst i ∈ vertices

variable {D : Network V I G}

structure Part (D : Network V I G) where
  verts : Finset V
  links : Finset I
  vsub : verts ⊆ D.vertices
  esub : links ⊆ D.edges
  endpoints : ∀ i ∈ links, D.src i ∈ verts ∧ D.dst i ∈ verts

def Part.density (A : Part D) (W : ℝ) := (A.links.card:ℝ) / (A.verts.card * W)
def Part.mass (A : Part D) (Y : ℝ) := (A.verts.card:ℝ)/Y

def Network.full (D : Network V I G) : Part D :=
  ⟨D.vertices,D.edges,Subset.rfl,Subset.rfl,D.inside⟩

structure State (D : Network V I G) (P : Subgroup (ℝ → G)) (Γ : Subgroup G) where
  A : Part D
  M : ℕ
  pos : 0 < M
  η : V → ℝ → G
  adjusted : ∀ v, η v ∈ valid P Γ 1
  good : ∀ i ∈ A.links, Edge P Γ M (D.p i) (D.q i) (D.left i)
    (D.path (D.src i) * η (D.src i)) (D.path (D.dst i) * η (D.dst i))

def Network.initial (D : Network V I G)
    (h : ∀ i ∈ D.edges, Edge P Γ 1 (D.p i) (D.q i) (D.left i)
      (D.path (D.src i)) (D.path (D.dst i))) : State D P Γ where
  A := D.full
  M := 1
  pos := one_pos
  η _ := 1
  adjusted _ := (valid P Γ 1).one_mem
  good i hi := by simpa using h i hi

def State.trim (X : State D P Γ) (A : Part D) (h : A.links ⊆ X.A.links) :
    State D P Γ := ⟨A,X.M,X.pos,X.η,X.adjusted,fun i hi => X.good i (h hi)⟩

def Part.source (A : Part D) (i : ↥A.links) : ↥A.verts :=
  ⟨D.src i.val,(A.endpoints _ i.property).1⟩
def Part.target (A : Part D) (i : ↥A.links) : ↥A.verts :=
  ⟨D.dst i.val,(A.endpoints _ i.property).2⟩

def State.current (X : State D P Γ) (v : V) := D.path v * X.η v

def Ready (X : State D P Γ) (B : Part D) (r : ℕ) :=
  ∃ A : ∀ x : ↥B.verts, Cluster P Γ X.M r (X.current x.val),
    ∀ i : ↥B.links, Copy (A (B.source i)) (A (B.target i))
      (D.p i.val) (D.q i.val) (D.left i.val)
end
end Liouville.Tower
