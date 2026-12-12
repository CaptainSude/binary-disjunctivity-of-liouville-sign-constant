import Liouville.BaseLayers
import Liouville.RankInduction
import Liouville.FilteredLaw
namespace Liouville
open Windows Filter Residues Residues.Cyclic OrbitPredictor
noncomputable section
namespace Interval

open Subgrid

def AmbientLaw (D : Catalog) (d : ℕ) :=
  ∀ c e : ℕ, ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : ContinuousMul G)
    (S : System (d+1) G) (P : Layers S),
    (D.O c).family ⊆ P.rows ∧ (D.O e).family ⊆ P.rows ∧
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E)
      (logCoord : (Vertex d → G) → E),
      BaseLayers (P.power (Vertex d)) logCoord ∧ LocalLeibman (P.power (Vertex d)) logCoord

theorem AmbientLaw.filtered {D : Catalog} {d : ℕ} (h : AmbientLaw D d) : FilteredLaw D d := by
  intro c e
  obtain ⟨G,hG,hT,hM,S,P,hc,he,E,hE,hR,hfd,logCoord,hp,hl⟩ := h c e
  exact ⟨G,hG,S,P,hc,he,_,ambient_tower hp.rational hl⟩

structure AmbientData (O : OrbitClass) (b : ℝ) where
  D : Catalog
  d : ℕ
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  room : 9*a ≤ b
  compatible : Compatible D O d
  scale : ReindexRoom a b d
  comparison : AmbientLaw D d

def AmbientData.band {O : OrbitClass} {b : ℝ} (A : AmbientData O b)
    (hm : MertensInput) : BandData O b :=
  let R : CellData O b := ⟨A.D,A.d,A.a,A.pos,A.small,A.room,A.compatible,
    A.scale,A.comparison.filtered.plain.segments.cells A.pos hm⟩
  R.band hm

end Interval

def AmbientInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ A : Interval.AmbientData (O.tables d) b,
        let B := A.band hm
        ∀ S : SeedLimits ((F.orbit hx B.pos B.small B.room).predictor hx),
          B.Returns hx F S hm

theorem AmbientInput.catalog {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : AmbientInput hm k admit) : CatalogInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨B,hB⟩ := h O ho d b hb X Q hx F
  exact ⟨B.band hm,hB⟩

theorem disjunctive_of_ambient (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ AmbientInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_catalog odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.catalog⟩

end
end Liouville
