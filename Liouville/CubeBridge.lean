import Liouville.CubeScheme
namespace Liouville
open Windows Residues Residues.Cyclic Filter Topology Subgrid OrbitPredictor
noncomputable section
namespace OrbitPredictor.TestMenus
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    (M : TestMenus P.a (X ∘ S.φ)) (hm : MertensInput)

def CubeGrids : Prop :=
  let L := M.chosen
  let B := L.atoms.basis hx
  ∀ i m K : ℕ, ∀ j l : Fin (K+1), j ≠ l →
    let u := B.part hm L.depth i m (Nat.succ_pos K) j
    let v := B.part hm L.depth i m (Nat.succ_pos K) l
    ∃ r : ℕ, ∃ D : Fit.WindowsModel B.data.W.X
        (fun c n => M.menu (i+1) c (B.family.chosen.φ n)) (r+1),
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ b s,
        let w := B.approxRow hm L.depth (i+1) b s
        ∀ᶠ n in (along : Filter ℕ),
          Fit.power (B.data.W.X n) (2*r+2) ((u-w).val n) ≤ Fit.residualCost (2*r+2) →
          Nonempty (Fit.Grid (D.model n).tiles ((u-w).val n) (B.data.W.pair (u-w) v n) ε C τ A)

theorem toGrids (h : M.CubeGrids hm) : M.Grids hm := by
  intro i m K j l hj
  obtain ⟨r,W,hr⟩ := h i m K j l hj
  exact ⟨r,W.scheme,hr⟩

def CubeEstimates : Prop :=
  ∃ h : M.CubeGrids hm, Nonempty ((M.chosen.atoms.basis hx).SampleReturns hm
    M.chosen.depth (M.powerTests hm (M.samples_of_grids hm (M.toGrids hm h))))

theorem cubeEstimates (h : M.CubeEstimates hm) : M.chosen.estimates hm := by
  obtain ⟨hg,hr⟩ := h
  exact M.powerEstimates hm ⟨M.samples_of_grids hm (M.toGrids hm hg),hr⟩

end OrbitPredictor.TestMenus
def CubeInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ (a : ℝ) (ha : 0 < a) (hu : 8*a < 1) (hab : 9*a ≤ b),
        let P := F.orbit hx ha hu hab
        ∀ S : SeedLimits (P.predictor hx), ∃ M : TestMenus P.a (X ∘ S.φ),
          TestMenus.CubeEstimates (S := S) M hm

theorem CubeInput.library {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : CubeInput hm k admit) : LibraryInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨a,ha,hu,hab,hM⟩ := h O ho d b hb X Q hx F
  refine ⟨a,ha,hu,hab,fun S => ?_⟩
  obtain ⟨M,he⟩ := hM S
  exact ⟨_,TestMenus.cubeEstimates (S := S) M hm he⟩

theorem disjunctive_of_cubes (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ CubeInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_charts odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.library⟩

end
end Liouville
