import Liouville.CatalogForecast
namespace Liouville
open Windows Filter Residues Residues.Cyclic OrbitPredictor
noncomputable section
namespace Interval

def PrimeComparison (D : Catalog) (d : ℕ) (a b : ℝ) :=
  ∀ i c e : ℕ, ∀ z : ℚ, ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
    ∀ᶠ x : ℕ in atTop, ∀ g w, (D.O c).onTiles (width a b i x) g →
      (D.O e).onTiles (width a b (i+1) x) w →
      ∀ u v : Finset (Band a x), Disjoint u v →
        Compare v (width a b (i+1) x) d (groupLift u g - (z:ℝ) • w) τ

structure BandData (O : OrbitClass) (b : ℝ) where
  D : Catalog
  d : ℕ
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  room : 9*a ≤ b
  compatible : Compatible D O d
  comparison : PrimeComparison D d a b

def ReturnHyp {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    (A : Schedule P.a (X ∘ S.φ)) (hm : MertensInput) (h : SmoothGrids (S := S) A hm) : Prop :=
  let M := A.menus
  let L := TestMenus.chosen (S := S) M
  Nonempty ((L.atoms.basis hx).SampleReturns hm
    L.depth (TestMenus.powerTests (S := S) M hm (TestMenus.samples_of_grids (S := S) M hm
      (TestMenus.toGrids (S := S) M hm (toCubeGrids A hm (restrictions_of_strides A hm
        (toStrides A hm h)))))))

namespace BandData
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {O : OrbitClass} {b : ℝ}
    (B : BandData O b) (hx : Tendsto X atTop atTop) (F : ForecastRows k X Q O b)
    (S : SeedLimits ((F.orbit hx B.pos B.small B.room).predictor hx))

theorem law : LiftLaw (S := S) (forecastSchedule B.D S) := by
  apply B.compatible.lift
  intro i c e z τ ht hu
  exact (hx.comp S.mono.tendsto_atTop).eventually (B.comparison i c e z τ ht hu)

def Returns (hm : MertensInput) : Prop :=
  ReturnHyp (S := S) (forecastSchedule B.D S) hm ((B.law hx F S).smooth hm)

theorem smooth {hm : MertensInput} (h : B.Returns hx F S hm) :
    SmoothEstimates (S := S) (forecastSchedule B.D S) hm :=
  ⟨(B.law hx F S).smooth hm,h⟩

end BandData
end Interval

def CatalogInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ B : Interval.BandData (O.tables d) b,
        ∀ S : SeedLimits ((F.orbit hx B.pos B.small B.room).predictor hx),
          B.Returns hx F S hm

theorem CatalogInput.smooth {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : CatalogInput hm k admit) : SmoothInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨B,hB⟩ := h O ho d b hb X Q hx F
  exact ⟨B.a,B.pos,B.small,B.room,fun S => ⟨_,B.smooth hx F S (hB S)⟩⟩

theorem disjunctive_of_catalog (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ CatalogInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_smooth odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.smooth⟩

end
end Liouville
