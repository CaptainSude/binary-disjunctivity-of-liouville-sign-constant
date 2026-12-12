import Liouville.NilCatalogInitial
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ} {F : Set Row}
  {X H i q d j k : ℕ} {S Q : Finset ℕ} {p η δ : ℝ}


def length (H : ℕ) := 100*(H:ℝ)
def site (H x : ℕ) := (x:ℝ)/length H
def size (X H : ℕ) := site H X
def height (X H : ℕ) := ⌈size X H⌉₊
def index (H : ℕ) (p : ℝ) (a : Pair) :=
  bucket p (site H a.1) a.2
def origin (H : ℕ) (p : ℝ) (j : ℕ) := ⌊(j:ℝ)*(H/p)⌋₊
def span (H : ℕ) (p : ℝ) := ⌈2*((H:ℝ)/p)⌉₊+2
def base (X : ℕ) (p : ℝ) := ⌊(X:ℝ)/(4*p)⌋₊
def band (p : ℝ) (Q : Finset ℕ) :=
  0 < p ∧ Q.Nonempty ∧ ∀ r : ℕ, r ∈ Q ↔ Nat.Prime r ∧ p ≤ r ∧ (r:ℝ) < 2*p

structure Phase (G : Type) where
  path : ℝ → G
  row : ℕ → ℝ

def hit (H q : ℕ) (f : ℕ → ℝ) (η : ℝ) (w : ℕ → Phase G) (a : Pair) (r : ℕ) :=
  η/4*H*(1/(a.2:ℝ)) /q <
    |∑ n ∈ Ioc (a.1/a.2) ((a.1+H)/a.2),
      if n%q = r then f n * (w a.1).row (a.2*n) else 0|

def reads (q x : ℕ) (g : Phase G) (y : Row) :=
  ∃ p : ℕ → ℝ, (∀ j, |p j| ≤ 1) ∧
    ∀ j, y j = p ((x+1+j)%q) * g.row (x+1+j)

def mismatch (T : Test d) (f : ℕ → ℝ) (x H : ℕ) :=
  ∃ g ∈ maskedFamily T.A T.K T.q, ∃ a b : ℕ, a ≤ b ∧ b ≤ H ∧
    T.ε*H < |∑ i ∈ Ico a b, f (x+1+i)*g i|

def pairLaw (M : Model P Γ) (ε : ℝ) (H : ℕ) (w : ℕ → Phase G) (a b : Pair) :=
  ∃ e : ℝ → G, Edge P Γ 1 b.2 a.2 e (w a.1).path (w b.1).path ∧
    ∀ t : ℝ, |(a.2:ℝ)*t/length H - site H a.1| ≤ 1 → Closure.box M.coord ε (e t)

def legal (M : Model P Γ) (ε : ℝ) (H : ℕ) (p : ℝ) (w : ℕ → Phase G) (a b : Pair) :=
  index H p a = index H p b ∧ b.2 < a.2 ∧ pairLaw M ε H w a b
end
end Liouville.Launch
