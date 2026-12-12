import Liouville.PrimeWindows
namespace Liouville
open Windows Residues Residues.Cyclic Filter Topology Subgrid OrbitPredictor
noncomputable section
namespace Interval
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    (A : Schedule P.a (X ∘ S.φ)) (hm : MertensInput)

def Strides : Prop :=
  let L := TestMenus.chosen (S := S) A.menus
  let B := L.atoms.basis hx
  ∀ i m K : ℕ, ∀ j l : Fin (K+1), j ≠ l →
    let u := B.part hm L.depth i m (Nat.succ_pos K) j
    let g := B.data.v (B.generator L.depth i m)
    let H := fun n => A.length (i+1) (B.family.chosen.φ n)
    let s := fun n => bin (colours P.a (Nat.succ_pos K) (B.data.W.X n)) l
    ∃ d : ℕ, 0 < d ∧ A.D.Inverse d ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in (along : Filter ℕ), OnStrides (s n) (H n) d (g n) ε C) ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ b z,
        let w := B.approxRow hm L.depth (i+1) b z
        ∀ᶠ n in (along : Filter ℕ), Compare (s n) (H n) d ((u-w).val n) τ

theorem restrictions_of_strides (hs : Strides (S := S) A hm) : Restrictions (S := S) A hm := by
  let L := TestMenus.chosen (S := S) A.menus
  let B := L.atoms.basis hx
  intro i m K j l hj u v
  obtain ⟨d,hd,hi,hdirect,hcompare⟩ := hs i m K j l hj
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2:ℕ)^d ≠ 0)
  refine ⟨d,hd,hi,r,hr,budget (2*r+2),(budget_pos _).le,fun ε he => ?_⟩
  obtain ⟨C,hC,hdir⟩ := hdirect (ε/2) (half_pos he)
  refine ⟨2*C,by positivity,?_⟩
  intro τ ht hu b z w
  exact prime_windows hm P.pos A B.family.chosen.mono B.family.chosen.large B.data.grows
    (i+1) hd hi hr (fun n => bin (colours P.a (Nat.succ_pos K) (B.data.W.X n)) l)
    (u-w).val (B.data.v (B.generator L.depth i m))
    (B.data.bounded _ (B.generator_mem L.depth i m)) he hC ht hdir (hcompare τ ht hu b z)

def StrideEstimates : Prop :=
  let M := A.menus
  let L := TestMenus.chosen (S := S) M
  ∃ h : Strides (S := S) A hm, Nonempty ((L.atoms.basis hx).SampleReturns hm
    L.depth (TestMenus.powerTests (S := S) M hm (TestMenus.samples_of_grids (S := S) M hm
      (TestMenus.toGrids (S := S) M hm (toCubeGrids A hm (restrictions_of_strides A hm h))))))

theorem strideEstimates (h : StrideEstimates (S := S) A hm) :
    (TestMenus.chosen (S := S) A.menus).estimates hm := by
  obtain ⟨hs,hr⟩ := h
  exact estimates (S := S) A hm ⟨restrictions_of_strides A hm hs,hr⟩

end Interval
def StrideInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ (a : ℝ) (ha : 0 < a) (hu : 8*a < 1) (hab : 9*a ≤ b),
        let P := F.orbit hx ha hu hab
        ∀ S : SeedLimits (P.predictor hx), ∃ M : Interval.Schedule P.a (X ∘ S.φ),
          Interval.StrideEstimates (S := S) M hm

theorem StrideInput.library {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : StrideInput hm k admit) : LibraryInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨a,ha,hu,hab,hM⟩ := h O ho d b hb X Q hx F
  refine ⟨a,ha,hu,hab,fun S => ?_⟩
  obtain ⟨M,he⟩ := hM S
  exact ⟨_,Interval.strideEstimates (S := S) M hm he⟩

theorem disjunctive_of_strides (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ StrideInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_charts odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.library⟩

end
end Liouville
