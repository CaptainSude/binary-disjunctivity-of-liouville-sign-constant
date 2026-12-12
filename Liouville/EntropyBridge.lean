import Liouville.RoundNet
import Liouville.SeedLabels
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {w : Fin k → Bit}

theorem LowRate.subseq {X : ℕ → ℕ} {D : Marks} (h : LowRate X D)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : LowRate (X ∘ φ) (D ∘ φ) := by
  intro e he
  filter_upwards [h e he] with B hB
  exact hφ.eventually hB

theorem WindowCore.cover_limit (A : WindowCore w) :
    ∃ m ∈ Set.Icc (0:ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => cover (A.X (φ n)) (A.exactTape (φ n))) atTop (𝓝 m) := by
  apply isCompact_Icc.tendsto_subseq' (x := fun n => cover (A.X n) (A.exactTape n))
  apply Eventually.frequently
  filter_upwards [A.grows.eventually (eventually_ge_atTop 2)] with n hn
  exact cover_unit (by linarith [harm_lower hn]) _

/-- The remaining count construction may refine the subsequence further. -/
def LowRateCountInput (k : ℕ) (structured : TestClass) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w : Fin k → Bit, ∀ A : WindowCore w,
    A.τ < 1/2 → structured A.family.allowed → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ m ∈ Set.Icc (0:ℝ) 1,
    Tendsto (fun n => cover (A.X (φ n)) (A.exactTape (φ n))) atTop (𝓝 m) →
    LowRate (A.X ∘ φ) (A.exactTape ∘ φ) → ExactMarks (A.exactTape ∘ φ) →
    (∀ᶠ n in atTop, k*diff (A.X (φ n)) (A.Q (φ n)) (A.exactTape (φ n)) < r) →
    Nonempty (CountWitness A)

theorem LowRateCountInput.toCountInput (hk : 0 < k) (pnt : PrimeAsymptotics)
    {structured : TestClass} (hs : ∀ allowed, structured allowed → ShortLists allowed)
    (count : LowRateCountInput k structured) : CountInput k structured := by
  obtain ⟨r,hr,hu,h⟩ := count
  refine ⟨r,hr,hu,?_⟩
  intro w A ht hz hst ha he
  obtain ⟨m,hm,φ,hφ,hl⟩ := A.cover_limit
  exact h w A ht hst φ hφ m hm hl ((A.label_rate pnt hk (hs _ hst) hz).subseq hφ.tendsto_atTop)
    (fun n => ha (φ n)) (hφ.tendsto_atTop.eventually he)

theorem disjunctive_of_rates (odd : OddInput) (pnt : PrimeAsymptotics)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, (∀ allowed, structured allowed → RealCovers allowed) ∧
      FirstInputs k structured ∧ LowRateCountInput k structured) : Disjunctive number := by
  apply disjunctive_of_inputs odd pnt
  intro k hk
  obtain ⟨s,hs,hf,hc⟩ := inputs k hk
  exact ⟨s,hf,hc.toCountInput (by omega) pnt (fun _ h => (hs _ h).lists)⟩

end
end Liouville
