import Liouville.BlockSamples
import Liouville.PlanBridge
namespace Liouville
open Windows Filter Residues Residues.Cyclic OrbitPredictor
noncomputable section
namespace Interval

namespace BandData
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {O : OrbitClass} {b : ℝ}
    (B : BandData O b) (hx : Tendsto X atTop atTop) (F : ForecastRows k X Q O b)
    (S : SeedLimits ((F.orbit hx B.pos B.small B.room).predictor hx))

def BlockPlans (hm : MertensInput) : Prop :=
  let L := TestMenus.chosen (S := S) (forecastSchedule B.D S).menus
  (L.atoms.basis hx).BlockPlans hm L.depth

theorem BlockPlans.plans {hm : MertensInput} (h : B.BlockPlans hx F S hm) :
    B.Plans hx F S hm :=
  Generated.Basis.plans_of_blocks _ _ _ _ h

end BandData
end Interval

def BlockInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ A : Interval.AmbientData (O.tables d) b,
        let B := A.band hm
        ∀ S : SeedLimits ((F.orbit hx B.pos B.small B.room).predictor hx),
          B.BlockPlans hx F S hm

theorem BlockInput.catalog {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : BlockInput hm k admit) : CatalogInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨B,hB⟩ := h O ho d b hb X Q hx F
  exact ⟨B.band hm,fun S => Generated.Basis.returns_of_plans _ _ _ _ ((hB S).plans _ _ _ _)⟩

theorem disjunctive_of_blocks (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ BlockInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_catalog odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.catalog⟩

end
end Liouville
