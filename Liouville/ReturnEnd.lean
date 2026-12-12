import Liouville.ReturnNarrow
namespace Liouville.Interval
open Fit Finset Filter Residues
noncomputable section
variable {a : ℝ} {X : ℕ → ℕ} (P : ReturnCatalog a X)

def BottomApprox (z : ℕ → Row) (ε : ℝ) :=
  ∃ O : OrbitClass, SmoothClass P.d O ∧ ∀ᶠ n in atTop, ∃ g : Row,
    (∀ t, |g t| ≤ 1) ∧ O.onTiles (width a P.b 5 (X n)) g ∧
    meanOn (X n) (fun t => (z n t - g t)^2) < (ε/4)^2

theorem ReturnCatalog.terminal {z : ℕ → Row} {ε : ℝ} (he : 0 < ε)
    (hz : BottomApprox P z ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ᶠ n in atTop,
      let W := returnWidth a P.b i (X n)
      ∀ f : Row, (∀ t, |f t| ≤ 1) → ∀ s : ℕ, stopAt a i (X n) ≤ s →
        s * positiveLen P.b (X n) ≤ W → W ≤ s * width a P.b 5 (X n) →
        Nonempty (Terminal (2^P.d-1) (pair (X n) (X n^2) (z n) (dilate s f))
          ε C (normAt (P.large n) W P.d s f)) := by
  obtain ⟨O,ho,hg⟩ := hz
  obtain ⟨C,hc,hd⟩ := smooth_slice ho he
  refine ⟨C,hc,fun i => ?_⟩
  have ht : 0 < ε/4 := by positivity
  have hb : 0 < P.b := by linarith [P.positive,P.wide]
  filter_upwards [hg,P.grows.eventually (width_tiny P.positive hb (2*i+5) ht)] with n hn hw
  intro W f hf s hs hl hu
  obtain ⟨g,hg',hO,hclose⟩ := hn
  have hp : 0 < s := (stop_pos _ _ _).trans_le hs
  have hle : s ≤ W := (Nat.le_mul_of_pos_right s (len_pos _ _)).trans hl
  apply terminal_tiles _ P.degree _ _ f g _ (hd _ _ _ _ hp hle (width_pos _ _ _ _) hu f g hf hO)
  have hm : 0 < mass (X n) (X n^2) := by linarith [harm_lower (P.large n)]
  have h₁ := pair_near hm ht hclose (f := dilate s f) (fun t => hf _)
  have h₂ := trace_gap (P.large n) hp hle ht hw.1 hw.2 f g hf hg'
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

end
end Liouville.Interval
