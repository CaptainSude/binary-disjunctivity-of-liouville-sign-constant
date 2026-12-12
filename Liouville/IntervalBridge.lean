import Liouville.IntervalWindows
namespace Liouville
open Windows Residues Residues.Cyclic Filter Topology Subgrid OrbitPredictor
noncomputable section
namespace Interval
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    (A : Schedule P.a (X ∘ S.φ)) (hm : MertensInput)

def Restrictions : Prop :=
  let L := TestMenus.chosen (S := S) A.menus
  let B := L.atoms.basis hx
  ∀ i m K : ℕ, ∀ j l : Fin (K+1), j ≠ l →
    let u := B.part hm L.depth i m (Nat.succ_pos K) j
    let v := B.part hm L.depth i m (Nat.succ_pos K) l
    ∃ d : ℕ, ∃ hd : 0 < d, ∃ hi : A.D.Inverse d, ∃ r : ℕ, ∃ h : 2^d = r+1,
    let D : Fit.WindowsModel B.data.W.X (fun c n => A.menus.menu (i+1) c (B.family.chosen.φ n)) (r+1) :=
      h ▸ A.windows B.family.chosen.mono B.family.chosen.large (i+1) hd hi
    ∃ E : ℝ, 0 ≤ E ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ b s,
        let w := B.approxRow hm L.depth (i+1) b s
        ∀ᶠ n in (along : Filter ℕ),
          Fit.power (B.data.W.X n) (2*r+2) ((u-w).val n) ≤ Fit.residualCost (2*r+2) →
          Nonempty (Fit.Grid (D.model n).tiles ((u-w).val n) (B.data.W.pair (u-w) v n) ε C τ E)

theorem toCubeGrids (h : Restrictions (S := S) A hm) : TestMenus.CubeGrids (S := S) A.menus hm := by
  intro i m K j l hj
  obtain ⟨d,hd,hi,r,hr,hg⟩ := h i m K j l hj
  let B := (TestMenus.chosen (S := S) A.menus).atoms.basis hx
  refine ⟨r,?_,?_⟩
  · exact hr ▸ A.windows B.family.chosen.mono B.family.chosen.large (i+1) hd hi
  exact hg

def Estimates : Prop :=
  let M := A.menus
  let L := TestMenus.chosen (S := S) M
  ∃ h : Restrictions (S := S) A hm, Nonempty ((L.atoms.basis hx).SampleReturns hm
    L.depth (TestMenus.powerTests (S := S) M hm (TestMenus.samples_of_grids (S := S) M hm
      (TestMenus.toGrids (S := S) M hm (toCubeGrids A hm h)))))

theorem estimates (h : Estimates (S := S) A hm) :
    (TestMenus.chosen (S := S) A.menus).estimates hm := by
  obtain ⟨hg,hr⟩ := h
  exact TestMenus.cubeEstimates (S := S) A.menus hm ⟨toCubeGrids A hm hg,hr⟩

end Interval
def IntervalInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ (a : ℝ) (ha : 0 < a) (hu : 8*a < 1) (hab : 9*a ≤ b),
        let P := F.orbit hx ha hu hab
        ∀ S : SeedLimits (P.predictor hx), ∃ M : Interval.Schedule P.a (X ∘ S.φ),
          Interval.Estimates (S := S) M hm

theorem IntervalInput.library {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : IntervalInput hm k admit) : LibraryInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨a,ha,hu,hab,hM⟩ := h O ho d b hb X Q hx F
  refine ⟨a,ha,hu,hab,fun S => ?_⟩
  obtain ⟨M,he⟩ := hM S
  exact ⟨_,Interval.estimates (S := S) M hm he⟩

theorem disjunctive_of_intervals (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ IntervalInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_charts odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.library⟩

end
end Liouville
