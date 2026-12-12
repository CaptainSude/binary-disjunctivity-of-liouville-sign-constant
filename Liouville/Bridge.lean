import Liouville.ExactTiles
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {w : Fin k → Bit}

/-- A subsequence is enough. The subsequence and Hilbert spaces may depend
on the chosen tile family and the word. -/
structure CountWitness (A : WindowCore w) where
  H : Type
  E : Type
  [nH : NormedAddCommGroup H]
  [iH : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  counts : CountModel H E
  data : PredictionData counts
  sub : ℕ → ℕ
  grows : Tendsto sub atTop atTop
  link : Tendsto (fun n => cover (A.X (sub n)) (A.exactTape (sub n))) atTop (𝓝 data.coverage)
  bound : k*data.error ≤ 1

/-- The unresolved passage from structured tests and low entropy to
the count system. The margin r may depend on the word length. -/
def CountInput (k : ℕ) (structured : TestClass) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w : Fin k → Bit, ∀ A : WindowCore w,
    A.τ < 1/2 → A.zeroEntropy → structured A.family.allowed → ExactMarks A.exactTape →
    (∀ᶠ n in atTop, k*diff (A.X n) (A.Q n) (A.exactTape n) < r) →
    Nonempty (CountWitness A)

attribute [local instance] CountWitness.nH CountWitness.iH CountWitness.complete
  CountWitness.nE CountWitness.iE

theorem recur_of_inputs (odd : OddInput) (pnt : PrimeAsymptotics)
    {structured : TestClass} (first : FirstInputs k structured)
    (second : CountInput k structured) (hk : 0 < k) (w : Fin k → Bit) (N : ℕ) :
    ∃ n ≥ N, occurs w n := by
  by_contra absent
  obtain ⟨r,hr,hu,build⟩ := second
  obtain ⟨A,ht,hz,hs,ha,h⟩ := missing_labels odd pnt first hk w absent hr
  obtain ⟨B⟩ := build w A ht hz hs ha (h.mono fun _ hn => hn.2)
  have hl : 2-r ≤ k*B.data.coverage :=
    ge_of_tendsto (B.link.const_mul (k:ℝ)) (B.grows.eventually (h.mono fun _ hn => hn.1.le))
  have hc := mul_le_mul_of_nonneg_left B.data.coverage_le_error (Nat.cast_nonneg (α := ℝ) k)
  linarith [B.bound]

theorem disjunctive_of_inputs (odd : OddInput) (pnt : PrimeAsymptotics)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, FirstInputs k structured ∧ CountInput k structured) :
    Disjunctive number := by
  intro k w N
  let w' : Fin (k+4) → Bit := fun i => if h : i.val < k then w ⟨i.val,h⟩ else 0
  obtain ⟨_,hf,hc⟩ := inputs (k+4) (by omega)
  obtain ⟨n,hn,h⟩ := recur_of_inputs odd pnt hf hc (by omega) w' N
  refine ⟨n,hn,fun i => ?_⟩
  rw [digits_number]
  simpa [w',i.isLt] using h ⟨i.val,by omega⟩

end
end Liouville
