import Liouville.ShortIntervals
namespace Liouville.Fit
open Filter Residues Sliding
noncomputable section
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ → Set Row} {m : ℕ}

structure SlidingLaw (S : ∀ a, Scheme X (T a) m) : Prop where
  inverse : ∀ ζ : ℝ, 0 < ζ → ∃ c ρ, 0 < ρ ∧
    ∀ᶠ a in atTop, ∀ᶠ n in atTop, ((S a).tiles n).Inverse c 1 ζ ρ
  patch : ∀ c e, 0 < e → ∃ d,
    ∀ᶠ a in atTop, ∀ᶠ n in atTop, ((S a).tiles n).Patch c (X n) (T a d n) 1 e
  intervals : ∀ d, ∃ O : OrbitClass, ShortIntervals O ∧
    ∀ e : ℝ, 0 < e → ∀ k : ℕ, ∀ᶠ a in atTop, ∀ᶠ n in atTop,
      ∃ W B : ℕ, 0 < W ∧ 0 < B ∧ B ≤ W ∧ (B:ℝ) ≤ W*e ∧
        1/((X n:ℝ)+1)*W ≤ mass (X n) (X n^2)*e ∧
        (∀ z, X n ≤ z → z < X n^2 → Room k B z) ∧
        ∀ g ∈ T a d n, O.onTiles W g

theorem SlidingLaw.cancellation {S : ∀ a, Scheme X (T a) m}
    (h : SlidingLaw S) : ReturnCancellation S := by
  refine ⟨h.inverse,h.patch,?_⟩
  intro d δ hd
  obtain ⟨O,ho,hs⟩ := h.intervals d
  have he : 0 < δ/9 := by positivity
  obtain ⟨k,hk⟩ := ho.uniform he
  filter_upwards [hs _ he k] with a ha
  filter_upwards [ha] with n hn
  obtain ⟨W,B,hw,hb,hbw,hbe,hsize,hr,hg⟩ := hn
  have hy : Dyadic (X n) (peak O B) (δ/9) := by
    intro z hz hz'
    have hp : 0 < z := lt_of_lt_of_le (by linarith [(S a).large n] : 0 < X n) hz
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (z:ℝ))).mp (hk B z (hr z hz hz'))
  intro g hmem
  exact (sliding_score ((S a).large n) hw he hb hbw hbe hsize (peak_spec O B).1
    (peak_spec O B).2 hy (hg g hmem) ((S a).unit d n g hmem)).trans_lt (by linarith)

end
end Liouville.Fit
