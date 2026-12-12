import Liouville.GeometryLaw
namespace Liouville
open Windows Filter Residues Residues.Cyclic OrbitPredictor
noncomputable section
namespace Interval

structure GeometryData (O : OrbitClass) (b : ℝ) where
  D : Catalog
  d : ℕ
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  room : 9*a ≤ b
  compatible : Compatible D O d
  scale : ReindexRoom a b d
  comparison : GeometryLaw D d

def GeometryData.band {O : OrbitClass} {b : ℝ} (A : GeometryData O b)
    (hm : MertensInput) : BandData O b :=
  let R : CellData O b := ⟨A.D,A.d,A.a,A.pos,A.small,A.room,A.compatible,
    A.scale,A.comparison.plain.segments.cells A.pos hm⟩
  R.band hm

end Interval

def GeometryInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ A : Interval.GeometryData (O.tables d) b,
        let B := A.band hm
        ∀ S : SeedLimits ((F.orbit hx B.pos B.small B.room).predictor hx),
          B.Returns hx F S hm

theorem GeometryInput.catalog {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : GeometryInput hm k admit) : CatalogInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨B,hB⟩ := h O ho d b hb X Q hx F
  exact ⟨B.band hm,hB⟩

theorem disjunctive_of_geometry (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ GeometryInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_catalog odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.catalog⟩

end
end Liouville
