import Liouville.LaunchNetwork
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ} {F : Set Row}
  {X H i q d j k : ℕ} {S Q : Finset ℕ} {p η δ : ℝ}

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY MalcevModel.group
variable {B : OrbitCharts} {m : MalcevModel B} {f : B.Y → ℝ} {K ε α : ℝ} {L : Finset (Test d)}

/-- Uniform version of the local comparison after projecting the paths. -/
def SieveAt (M : Model P Γ) (W : Set (Phase G)) (q : ℕ) (η ε : ℝ)
    (k N : ℕ) (L : Finset (Test d)) :=
  ∀ (H : ℕ) (p : ℝ), 0 < p → 10 ≤ (H:ℝ)/p → N ≤ span H p →
    ∀ (w : ℕ → Phase G) (j r : ℕ) (t : Finset Pair), t.card = k+1 →
      (∀ a ∈ t, p ≤ a.2 ∧ (a.2:ℝ) < 2*p ∧ index H p a = j ∧
        w a.1 ∈ W ∧ hit H q sign η w a r) →
      (∀ a ∈ t, ∀ b ∈ t, a.2 = b.2 → a = b) →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ legal M ε H p w a b) ∨
      ∃ T ∈ L, mismatch T sign (origin H p j) (span H p)

def Sifting (M : Model P Γ) (W : Set (Phase G)) (d q : ℕ) (η : ℝ) :=
  ∃ (ε : ℝ) (k N : ℕ) (L : Finset (Test d)), 0 ≤ ε ∧ 0 < k ∧
    SieveAt M W q η ε k N L

def Free (M : Model P Γ) (g : ℝ → G) (x H : ℕ) (a : Fin M.h → ℤ) (b : ℕ) (C : ℝ) :=
  ∀ z : Polynomial ℝ, (∀ t, M.Z.FormValue g a t = z.eval t) →
    ¬ Horizontal z (Priming.window (site H x) (length H)) b C

def HorizontalTests (M : Model P Γ) (W : Set (Phase G)) (d q : ℕ) (η : ℝ) :=
  ∀ a : Fin M.h → ℤ, a ≠ 0 → ∀ b c : ℕ,
    ∃ (N : ℕ) (L : Finset (Test d)), ∀ H ≥ N, ∀ (x : ℕ) (g : Phase G), g ∈ W →
      ∀ y : Row, reads q x g y → η*H ≤ |localSum H x y| →
      (∀ T ∈ L, ¬ mismatch T sign x H) → Free M g.path x H a b c

def Shape (C : Coeff.Chart M) (W : Set (Phase G)) :=
  (∃ (v : Fin M.z) (J : Fin M.h → Fin M.h → ℤ),
    Tile.Skew J ∧ (∃ i, J i ≠ 0) ∧ ∀ i j, C.J v i j = (J i j:ℝ)/2) ∨
  ∃ F : C(Abelian.Torus M.h, ℝ), ∀ g ∈ W, ∀ n,
    g.row n = F (Abelian.angles (Tile.radians M g.path n))

structure Scheme (M : Model P Γ) (F : Set Row) (d q : ℕ) (η : ℝ) where
  C : Coeff.Chart M
  W : Set (Phase G)
  paths : ∀ w ∈ W, w.path ∈ P
  decode : ∀ y ∈ F, ∀ x, ∃ g ∈ W, reads q x g y
  shape : Shape C W
  tests : HorizontalTests M W d q η
  sift : Sifting M W d q η

end
end Liouville.Launch
