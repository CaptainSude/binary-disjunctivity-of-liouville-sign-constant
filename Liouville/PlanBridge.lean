import Liouville.SamplePlan
import Liouville.AmbientBridge
namespace Liouville
open Windows Filter Residues Residues.Cyclic OrbitPredictor
noncomputable section
namespace Interval

def PlanHyp {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    (A : Schedule P.a (X ∘ S.φ)) (hm : MertensInput) (h : SmoothGrids (S := S) A hm) : Prop :=
  let M := A.menus
  let L := TestMenus.chosen (S := S) M
  (L.atoms.basis hx).Plans hm
    L.depth (TestMenus.powerTests (S := S) M hm (TestMenus.samples_of_grids (S := S) M hm
      (TestMenus.toGrids (S := S) M hm (toCubeGrids A hm (restrictions_of_strides A hm
        (toStrides A hm h))))))

namespace BandData
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {O : OrbitClass} {b : ℝ}
    (B : BandData O b) (hx : Tendsto X atTop atTop) (F : ForecastRows k X Q O b)
    (S : SeedLimits ((F.orbit hx B.pos B.small B.room).predictor hx))

def Plans (hm : MertensInput) : Prop :=
  PlanHyp (S := S) (forecastSchedule B.D S) hm ((B.law hx F S).smooth hm)

end BandData
end Interval

def PlanInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ A : Interval.AmbientData (O.tables d) b,
        let B := A.band hm
        ∀ S : SeedLimits ((F.orbit hx B.pos B.small B.room).predictor hx),
          B.Plans hx F S hm

theorem PlanInput.catalog {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : PlanInput hm k admit) : CatalogInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨B,hB⟩ := h O ho d b hb X Q hx F
  exact ⟨B.band hm,fun S => Generated.Basis.returns_of_plans _ _ _ _ (hB S)⟩

theorem disjunctive_of_plan (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ PlanInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_catalog odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.catalog⟩

end
end Liouville
