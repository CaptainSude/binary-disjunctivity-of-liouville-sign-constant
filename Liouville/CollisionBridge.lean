import Liouville.CollisionMesh
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision
noncomputable section

/-- The construction of the lifted cells and the consequences of
propagation for that construction remain hypotheses. -/
def LiftStep (F : Set Fit.Row) :=
  ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ bad : ℕ → ℕ → ℕ → Prop,
    (∀ j, Rare A (bad j)) ∧
    ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many A F η δ (φ n) (S n)) →
      (∀ n, ∀ x ∈ S n, ∀ j ≤ n, ¬ bad j (φ n) x) →
      ∃ G : ℕ → Mesh, Mesh.MixingSequence G ∧
        (Mesh.Propagation G → ∃ B : Sliding.Parameters,
          ∃ᶠ n in atTop, Cluster B (A.X (φ n)) (A.H (φ n)))

theorem LiftStep.extract {F : Set Fit.Row} (h : LiftStep F) : Extraction F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hs
  obtain ⟨G,hl,hc⟩ := hg φ S ht hm hs
  exact hc hl.propagate

def LiftInduction (level : ℕ → Set Fit.Row → Prop) :=
  (∀ F, level 0 F → ∃ q, 0 < q ∧ PeriodicRows q F) ∧
  ∀ d, (∀ e ≤ d, ∀ G, level e G → Few G) →
    ∀ F, level (d+1) F → LiftStep F

theorem LiftInduction.tower {level : ℕ → Set Fit.Row → Prop} (h : LiftInduction level) :
    Sliding.Tower level :=
  ⟨h.1,fun d ih F hf => (h.2 d ih F hf).extract⟩

def LiftCatalogs (admit : OrbitClass → Prop) :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ∃ level : ℕ → Set Fit.Row → Prop, LiftInduction level ∧ ChartCover level (D.O c)

theorem LiftCatalogs.modes {admit : OrbitClass → Prop} (h : LiftCatalogs admit) :
    ModeCatalogs admit := by
  intro O ho j
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  refine ⟨D,d,hc,hg,h0,fun c => ?_⟩
  obtain ⟨level,hi,ha⟩ := hs c
  exact ⟨level,hi.tower,ha⟩

theorem disjunctive_of_lift_catalogs (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (ht : DyadicMean) (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LiftCatalogs (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_mode_catalogs odd pnt hm ht
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.modes⟩

end
end Liouville
