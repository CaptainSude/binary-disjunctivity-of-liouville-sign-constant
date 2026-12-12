import Liouville.FlatFields
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision
noncomputable section

def ClassTwoStep (F : Set Fit.Row) :=
  ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ bad : ℕ → ℕ → ℕ → Prop,
    (∀ j, Rare A (bad j)) ∧
    ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many A F η δ (φ n) (S n)) →
      (∀ n, ∀ x ∈ S n, ∀ j ≤ n, ¬ bad j (φ n) x) →
      ∃ G : ℕ → Mesh, Mesh.MixingSequence G ∧
        (Nonabelian G ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields G b n K),
          D.Tracks → ∃ B : Sliding.Parameters,
          ∃ᶠ n in atTop, Cluster B (A.X (φ n)) (A.H (φ n)))

theorem ClassTwoStep.liftStep {F : Set Fit.Row} (h : ClassTwoStep F) : LiftStep F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hs
  obtain ⟨G,hl,hc⟩ := hg φ S ht hm hs
  refine ⟨G,hl,?_⟩
  rcases hc with hn|⟨b,n,K,D,hD⟩
  · exact (hn.impossible hl).elim
  exact fun hp => hD (D.tracks hp)

def ClassTwoInduction (level : ℕ → Set Fit.Row → Prop) :=
  (∀ F, level 0 F → ∃ q, 0 < q ∧ PeriodicRows q F) ∧
  ∀ d, (∀ e ≤ d, ∀ G, level e G → Few G) →
    ∀ F, level (d+1) F → ClassTwoStep F

theorem ClassTwoInduction.liftInduction {level : ℕ → Set Fit.Row → Prop} (h : ClassTwoInduction level) :
    LiftInduction level :=
  ⟨h.1,fun d ih F hf => (h.2 d ih F hf).liftStep⟩

def ClassTwoCatalogs (admit : OrbitClass → Prop) :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ∃ level : ℕ → Set Fit.Row → Prop, ClassTwoInduction level ∧ ChartCover level (D.O c)

theorem ClassTwoCatalogs.lifts {admit : OrbitClass → Prop} (h : ClassTwoCatalogs admit) :
    LiftCatalogs admit := by
  intro O ho j
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  refine ⟨D,d,hc,hg,h0,fun c => ?_⟩
  obtain ⟨level,hi,ha⟩ := hs c
  exact ⟨level,hi.liftInduction,ha⟩

theorem disjunctive_of_class_two_catalogs (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (ht : DyadicMean) (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ ClassTwoCatalogs (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_lift_catalogs odd pnt hm ht
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.lifts⟩

end
end Liouville
