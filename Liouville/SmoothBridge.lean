import Liouville.OneCut
namespace Liouville
open Windows Residues Residues.Cyclic Filter Topology Subgrid OrbitPredictor
noncomputable section
namespace Interval
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    (A : Schedule P.a (X ∘ S.φ)) (hm : MertensInput)

def SmoothGrids : Prop :=
  let L := TestMenus.chosen (S := S) A.menus
  let B := L.atoms.basis hx
  ∀ i m K : ℕ, ∀ j l : Fin (K+1), j ≠ l →
    let u := B.part hm L.depth i m (Nat.succ_pos K) j
    let g := B.data.v (B.generator L.depth i m)
    let H := fun n => A.length (i+1) (B.family.chosen.φ n)
    let s := fun n => bin (colours P.a (Nat.succ_pos K) (B.data.W.X n)) l
    ∃ d : ℕ, 0 < d ∧ A.D.Inverse d ∧
      (∃ O : OrbitClass, SmoothClass d O ∧
        ∀ᶠ n in (along : Filter ℕ), ∃ R : ℕ, 0 < R ∧ O.onTiles R (g n) ∧
          ∀ t : s n, H n ≤ prime (s n) t * R) ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ b z,
        let w := B.approxRow hm L.depth (i+1) b z
        ∀ᶠ n in (along : Filter ℕ), Compare (s n) (H n) d ((u-w).val n) τ

theorem toStrides (hs : SmoothGrids (S := S) A hm) : Strides (S := S) A hm := by
  intro i m K j l hj
  obtain ⟨d,hd,hi,⟨O,ho,ht⟩,hc⟩ := hs i m K j l hj
  refine ⟨d,hd,hi,?_,hc⟩
  intro ε he
  obtain ⟨C,hC,h⟩ := ho.strides (a := P.a) he
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨R,hR,hg,hw⟩ := hn
  exact h _ _ R hR _ hw _ hg

def SmoothEstimates : Prop :=
  let M := A.menus
  let L := TestMenus.chosen (S := S) M
  ∃ h : SmoothGrids (S := S) A hm, Nonempty ((L.atoms.basis hx).SampleReturns hm
    L.depth (TestMenus.powerTests (S := S) M hm (TestMenus.samples_of_grids (S := S) M hm
      (TestMenus.toGrids (S := S) M hm (toCubeGrids A hm (restrictions_of_strides A hm
        (toStrides A hm h)))))))

theorem smoothEstimates (h : SmoothEstimates (S := S) A hm) :
    (TestMenus.chosen (S := S) A.menus).estimates hm := by
  obtain ⟨hs,hr⟩ := h
  exact strideEstimates (S := S) A hm ⟨toStrides A hm hs,hr⟩

end Interval
def SmoothInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ (a : ℝ) (ha : 0 < a) (hu : 8*a < 1) (hab : 9*a ≤ b),
        let P := F.orbit hx ha hu hab
        ∀ S : SeedLimits (P.predictor hx), ∃ M : Interval.Schedule P.a (X ∘ S.φ),
          Interval.SmoothEstimates (S := S) M hm

theorem SmoothInput.library {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : SmoothInput hm k admit) : LibraryInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨a,ha,hu,hab,hM⟩ := h O ho d b hb X Q hx F
  refine ⟨a,ha,hu,hab,fun S => ?_⟩
  obtain ⟨M,he⟩ := hM S
  exact ⟨_,Interval.smoothEstimates (S := S) M hm he⟩

theorem disjunctive_of_smooth (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ SmoothInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_charts odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.library⟩

end
end Liouville
