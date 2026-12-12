import Liouville.ForecastRows
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section

/-- After producing the real forecast, choose a sufficiently small exponent.
The extra arrays and their depths may depend on the extracted seed limits. -/
def LibraryInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ (a : ℝ) (ha : 0 < a) (hu : 8*a < 1) (hab : 9*a ≤ b),
        let P := F.orbit hx ha hu hab
        ∀ S : SeedLimits (P.predictor hx), ∃ L : P.Library hx S, L.estimates hm

theorem LibraryInput.orbits {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : LibraryInput hm k admit) (pnt : PrimeAsymptotics) (hk : 0 < k) :
    OrbitInput hm k (TestsIn admit) := by
  intro w A _ hs φ hφ
  obtain ⟨O,ho,b,hb,⟨F⟩⟩ := A.rows pnt hk hs
  have hx := A.grows.comp hφ.tendsto_atTop
  obtain ⟨a,ha,hu,hab,hl⟩ := h O ho _ b hb _ _ hx (F.subseq hφ)
  exact ⟨(F.subseq hφ).orbit hx ha hu hab,hl⟩

theorem disjunctive_of_forecasts (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, ∃ admit : OrbitClass → Prop,
      FirstInputs k (TestsIn admit) ∧ LibraryInput hm k admit) : Disjunctive number := by
  apply disjunctive_of_orbits odd pnt hm
  intro k hk
  obtain ⟨admit,hf,hl⟩ := inputs k hk
  exact ⟨TestsIn admit,fun _ h => h.orbits.real,hf,hl.orbits pnt (by omega)⟩

end
end Liouville
