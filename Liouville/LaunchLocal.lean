import Liouville.LaunchScheme
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ} {F : Set Row}
  {X H i q d j k : ℕ} {S Q : Finset ℕ} {p η δ : ℝ}

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY MalcevModel.group
variable {B : OrbitCharts} {m : MalcevModel B} {f : B.Y → ℝ} {K ε α : ℝ} {L : Finset (Test d)}

open Closure

def sample (m : MalcevModel B) (f : B.Y → ℝ) (g : ℝ → m.H) (n : ℕ) :=
  f (m.project (g n))

/-- A bounded number of subinterval restrictions of lower dimensional
polynomial nilsequences, each allowing a fixed periodic multiplier.
Only the chart, Lipschitz bound and period of a test are used here. -/
def Mixture (L : Finset (Test d)) (k H : ℕ) (y : Row) :=
  ∃ u : Fin k → Row,
    (∀ j, (∀ i, u j i = 0) ∨
      ∃ T ∈ L, ∃ z ∈ maskedFamily T.A T.K T.q, ∃ a b : ℕ, a ≤ b ∧ b ≤ H ∧
        ∀ i, u j i = if i ∈ Ico a b then z i else 0) ∧
    ∀ i < H, y i = ∑ j, u j i

def character (m : MalcevModel B) (χ : m.H → ℝ) :=
  (∀ a b, χ (a*b) = χ a + χ b) ∧ (∀ a ∈ m.lattice, ∃ z : ℤ, χ a = z) ∧
  (∃ a, χ a ≠ 0) ∧ ∃ D : ℝ, ∀ a, box m.coord 1 a → |χ a| ≤ D

/-- Rational horizontal factorization in an ordinary polynomial chart. -/
def FactorInput :=
  ∀ (B : OrbitCharts) (m : MalcevModel B) (K : ℝ) (f : B.Y → ℝ), 0 ≤ K →
    Observable K f → ∀ χ, character m χ → ∀ (b c : ℕ) (ε : ℝ), 0 < ε →
    ∃ (k N : ℕ) (L : Finset (Test m.dim)), ∀ H ≥ N, ∀ (x : ℕ) (g : ℝ → m.H),
      Poly m.coord m.degree g → ∀ z : Polynomial ℝ, (∀ t, χ (g t) = z.eval t) →
        Horizontal z (Set.Icc (x:ℝ) (x+H:ℝ)) b c →
        ∃ y, Mixture L k H y ∧ ∀ i < H, |sample m f g (x+1+i) - y i| ≤ ε

/-- Comparability in the full group. The right polynomial lies in the
lattice at every integer. -/
def Comparable (m : MalcevModel B) (D : ℕ) (C : ℝ) (x H : ℕ) (g h : ℝ → m.H) :=
  ∃ e γ : ℝ → m.H, Poly m.coord D e ∧ Poly m.coord D γ ∧
    (∀ n : ℤ, γ n ∈ m.lattice) ∧ (∀ t, g t = e t * h t * γ t) ∧
    ∀ t : ℝ, |t-x| ≤ 200*H → box m.coord C (e t)

/-- Local nilsequence large sieve in a common window. The alternative
involving proper subgroups or invariant quotients is written as a
correlation with a finite sum of lower dimensional rows. -/
def SieveInput :=
  ∀ (B : OrbitCharts) (m : MalcevModel B) (K : ℝ) (f : B.Y → ℝ), 0 ≤ K →
    Observable K f → 0 < m.dim → ∀ η : ℝ, 0 < η →
    ∃ (k N D : ℕ) (C δ : ℝ) (l : ℕ) (L : Finset (Test m.dim)),
      0 < k ∧ 0 < δ ∧ ∀ H ≥ N, ∀ (x : ℕ) (u : Row), (∀ i, |u i| ≤ 1) →
      ∀ (ι : Type) (s : Finset ι), s.card = k+1 →
        ∀ (a b : ι → ℕ) (g : ι → ℝ → m.H),
        (∀ j ∈ s, x ≤ a j ∧ b j ≤ x+H ∧ H ≤ 10*(b j-a j) ∧
          Poly m.coord m.degree (g j) ∧
          η*H < |∑ n ∈ Ioc (a j) (b j), u n * sample m f (g j) n|) →
        (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ Comparable m D C x H (g i) (g j) ∧
          Comparable m D C x H (g j) (g i)) ∨
        ∃ y, Mixture L l H y ∧ δ*H < |∑ i ∈ range H, u (x+1+i)*y i|

/-- Mal'cev coordinates on the class at most two quotient. -/
structure QuotientChart (m : MalcevModel B) (D : ℕ) (M : Model P Γ) where
  π : m.H →* G
  lattice : ∀ a ∈ m.lattice, π a ∈ Γ
  paths : ∀ g : ℝ → m.H, Poly m.coord D g → π ∘ g ∈ P
  bounded : ∀ C : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ a, box m.coord C a → box M.coord C' (π a)
  tor : ∀ a : Fin M.h → ℤ, a ≠ 0 →
    character m (fun z => ∑ i, (a i:ℝ)*M.Z.hor (π z) i)
  C : Coeff.Chart M
  cases :
    (∃ (v : Fin M.z) (J : Fin M.h → Fin M.h → ℤ), Tile.Skew J ∧
      (∃ i, J i ≠ 0) ∧ ∀ i j, C.J v i j = (J i j:ℝ)/2) ∨
    ∃ F : C(Abelian.Torus M.h, B.Y), ∀ z,
      m.project z = F (Abelian.angles (fun i => 2 * Real.pi * M.Z.hor (π z) i))

def ChartInput :=
  ∀ (B : OrbitCharts) (m : MalcevModel B), 0 < m.dim → ∀ D : ℕ,
    ∃ (G : Type) (_ : Group G) (P : Subgroup (ℝ → G)) (Γ : Subgroup G)
      (M : Model P Γ), Nonempty (QuotientChart m D M)

end
end Liouville.Launch
