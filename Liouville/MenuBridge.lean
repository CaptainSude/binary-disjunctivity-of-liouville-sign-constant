import Liouville.UniformScore
import Liouville.ChartInverse

namespace Liouville
open Windows Residues Residues.Cyclic Filter Topology Subgrid
noncomputable section
namespace OrbitPredictor.TestMenus
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    (M : TestMenus P.a (X ∘ S.φ)) (hm : MertensInput)

def chosen : P.Library hx S := M.library.choose

def Samples : Prop :=
  let L := M.chosen
  let B := L.atoms.basis hx
  ∀ i m K : ℕ, ∀ j l : Fin (K+1), j ≠ l →
    let u := B.part hm L.depth i m (Nat.succ_pos K) j
    let v := B.part hm L.depth i m (Nat.succ_pos K) l
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℕ,
        ∀ b r, let w := B.approxRow hm L.depth (i+1) b r
               ‖B.target hm L.depth i u - B.data.W.space.inc w‖ < δ →
               ∀ᶠ n in (along : Filter ℕ),
                 (∀ g ∈ M.menu (i+1) c (B.family.chosen.φ n),
                   score (B.data.W.X n) ((u-w).val n) g < δ) →
                 Nonempty (LiftSample (B.data.W.pair (u-w) v n) ε C τ A)

theorem tests (hs : M.Samples hm) :
    (M.chosen.atoms.basis hx).CountableTests hm M.chosen.depth := by
  intro i m K hk j l hj
  cases K with
  | zero => omega
  | succ K =>
    obtain ⟨A,ha,h⟩ := hs i m K j l hj
    refine ⟨A,ha,fun ε he => ?_⟩
    obtain ⟨C,hC,hc⟩ := h ε he
    refine ⟨C,hC,fun τ ht hu => ?_⟩
    obtain ⟨δ,hd,c,hδ⟩ := hc τ ht hu
    have hcap : M.Captures M.chosen := M.library.choose_spec.1
    obtain ⟨b,r,hr,hs'⟩ := hcap.uniform hm i m K j (lt_min hd ht)
    refine ⟨_,(lt_min_iff.mp hr).2.le,?_⟩
    apply Eventually.frequently
    filter_upwards [hs' c,hδ b r (lt_min_iff.mp hr).1] with n hn hn'
    exact hn' (fun g hg => (lt_min_iff.mp (hn g hg)).1)

def Estimates : Prop :=
  ∃ hs : M.Samples hm, Nonempty ((M.chosen.atoms.basis hx).SampleReturns hm
    M.chosen.depth (M.tests hm hs))

theorem estimates (h : M.Estimates hm) : M.chosen.estimates hm := by
  obtain ⟨hs,hr⟩ := h
  exact ⟨M.tests hm hs,hr⟩

end OrbitPredictor.TestMenus
open OrbitPredictor

def MenuInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ (a : ℝ) (ha : 0 < a) (hu : 8*a < 1) (hab : 9*a ≤ b),
        let P := F.orbit hx ha hu hab
        ∀ S : SeedLimits (P.predictor hx), ∃ M : TestMenus P.a (X ∘ S.φ),
          TestMenus.Estimates (S := S) M hm

theorem MenuInput.library {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : MenuInput hm k admit) : LibraryInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨a,ha,hu,hab,hM⟩ := h O ho d b hb X Q hx F
  refine ⟨a,ha,hu,hab,fun S => ?_⟩
  obtain ⟨M,he⟩ := hM S
  exact ⟨_,TestMenus.estimates (S := S) M hm he⟩

theorem disjunctive_of_menus (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ MenuInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_charts odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.library⟩

end
end Liouville
