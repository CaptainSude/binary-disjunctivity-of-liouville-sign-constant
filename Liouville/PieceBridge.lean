import Liouville.PieceSamples
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding
noncomputable section

def PieceInput (admit : OrbitClass → Prop) : Prop :=
  ∀ O, admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∃ A : Interval.AmbientData (O.tables d) b,
      (∀ c, ShortIntervals (A.D.O c)) ∧ Interval.PieceLaw A.D A.d A.a b

theorem PieceInput.blocks {admit : OrbitClass → Prop} (h : PieceInput admit)
    (hm : MertensInput) (k : ℕ) : BlockInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨A,hs,hl⟩ := h O ho d b hb
  exact ⟨A,fun S => (A.band hm).blocks_of_pieces hx F S hm (A.scale.zero A.pos) hs hl⟩

theorem disjunctive_of_pieces (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ PieceInput (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_blocks odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.blocks hm k⟩

end
end Liouville
