import Liouville.DifferenceDegree
namespace Liouville.Subgrid
open Interval
noncomputable section
variable {k d r m : ℕ} {G : Type} [Group G] {S : System k G} {C : ℝ}

def diffWord : List (Fin k → ℕ) → Path k G → Path k G
  | [], g => g
  | h :: l, g => diffWord l (fun n => g (n+h) * (g n)⁻¹)

def scalarWord : List (Fin k → ℕ) → BoxTest k → BoxTest k
  | [], F => F
  | h :: l, F => scalarWord l (fun n => F (n+h) - F n)

theorem word_zero {F : BoxTest k} (h : differences r F) (l : List (Fin k → ℕ))
    (hl : r ≤ l.length) (n : Fin k → ℕ) : scalarWord l F n = 0 := by
  induction l generalizing F r with
  | nil =>
    have hr : r = 0 := by simpa using hl
    subst r
    exact h n
  | cons a l ih =>
    cases r with
    | zero =>
      rw [differences] at h
      exact ih (r := 0) (F := fun x => F (x+a)-F x)
        (differences_zero 0 (fun x => by simp [h])) (Nat.zero_le _)
    | succ r =>
      rw [differences] at h
      exact ih (h a) (by simpa using hl)

theorem differences_of_words {F : BoxTest k}
    (h : ∀ l : List (Fin k → ℕ), l.length = r → ∀ n, scalarWord l F n = 0) :
    differences r F := by
  induction r generalizing F with
  | zero => exact h [] rfl
  | succ r ih =>
    rw [differences]
    intro a
    apply ih
    exact fun l hl => h (a::l) (by simp [hl])

theorem Direction.word_character (D : Direction G) (l : List (Fin k → ℕ))
    (g : Path k G) (n : Fin k → ℕ) :
    scalarWord l (fun z => D.χ (g z)) n = D.χ (diffWord l g n) := by
  induction l generalizing g with
  | nil => rfl
  | cons h l ih =>
    rw [scalarWord,diffWord,← ih]
    simp only [D.add,D.neg,sub_eq_add_neg]

theorem Direction.word_line (D : Direction G) (l : List (Fin k → ℕ))
    (F : BoxTest k) (n : Fin k → ℕ) :
    diffWord l (fun z => D.line (F z)) n = D.line (scalarWord l F n) := by
  induction l generalizing F with
  | nil => rfl
  | cons h l ih =>
    rw [scalarWord,diffWord,← ih]
    simp only [sub_eq_add_neg,D.mul,D.line_neg]

structure Layers (S : System k G) where
  group : ℕ → Subgroup G
  decreasing : Antitone group
  paths : ∀ g : Path k G, g ∈ S.paths ↔
    ∀ l : List (Fin k → ℕ), ∀ n, diffWord l g n ∈ group l.length

structure AxisData (P : Layers S) (d m : ℕ) (C : ℝ) where
  D : Direction G
  rank : ℕ
  degree : rank ≤ d
  along : ∀ t, D.line t ∈ P.group rank
  vanishes : ∀ x ∈ P.group (rank+1), D.χ x = 0
  period : D.line m ∈ S.lattice
  lip : ∀ φ ∈ S.tests, ∀ t u w,
    |φ (D.line t * w) - φ (D.line u * w)| ≤ C*|t-u|

namespace AxisData
variable {P : Layers S} (A : AxisData P d m C)

def horizontal : Horizontal S d m C where
  D := A.D
  rank := A.rank
  period := A.period
  lip := A.lip
  lift := by
    intro c hc
    rw [P.paths]
    intro l n
    rw [A.D.word_line l (fun z : Fin k → ℕ => poly c (fun i => (z i:ℝ)))]
    by_cases h : l.length ≤ A.rank
    · exact P.decreasing h (A.along _)
    rw [word_zero (support_degree hc) l (by omega) n,A.D.line_zero]
    exact (P.group _).one_mem

theorem reads {g : Path k G} (hg : g ∈ S.paths) : ∃ c, A.horizontal.Reads g c := by
  apply A.horizontal.reads_of_difference A.degree
  apply differences_of_words
  intro l hl n
  rw [Direction.word_character]
  apply A.vanishes
  exact hl ▸ (P.paths g).mp hg l n

end AxisData
end
end Liouville.Subgrid
