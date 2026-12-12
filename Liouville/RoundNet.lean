import Liouville.ForecastCode
namespace Liouville.Residues.Cyclic
open Finset Filter Topology BitBook
noncomputable section

def bitReal (b : Bool) : ℝ := if b then 1 else 0

theorem round_error (b : Bool) {x y : ℝ} (h : |x-y| ≤ 1/4) :
    bitMiss (decide (1/2 ≤ x)) b ≤ 4*|bitReal b-y| := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  simp only [one_div] at ⊢
  cases b <;> by_cases he : (2:ℝ)⁻¹ ≤ x <;> simp [he, bitMiss,bitReal] <;>
    first | positivity | linarith [le_abs_self y,le_abs_self (1-y)]

/-- Approximate each test on its entire tile by a real sequence. The
covering family for the translated blocks is uniform in the tile length. -/
def RealCovers : TestClass := fun allowed =>
  ∀ δ : ℝ, 0 < δ → ∃ family : ℕ → (ℕ → ℝ) → Prop,
    (∀ᶠ T in atTop, ∀ b, (allowed T b ∨ b = fun _ => false) →
      ∃ g, family T g ∧ ∑ i ∈ range T, |bitReal (b i) - g i| ≤ T*δ) ∧
    ∀ z : ℝ, 0 < z → ∀ᶠ B : ℕ in atTop, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ B*z ∧
      ∃ net : Fin N → Fin B → ℝ, ∀ᶠ T in atTop, ∀ g, family T g →
        ∀ a < T-B, ∃ r, ∀ i : Fin B, |net r i - g (a+i.val)| ≤ 1/4

theorem RealCovers.lists {allowed} (h : RealCovers allowed) : ShortLists allowed := by
  intro e he z hz
  obtain ⟨family,hf,hc⟩ := h (e/4) (by positivity)
  filter_upwards [hc z hz] with B hB
  obtain ⟨N,hN,hlog,net,hn⟩ := hB
  refine ⟨⟨N,hN,fun r i => decide (1/2 ≤ net r i)⟩,hlog,?_⟩
  filter_upwards [hf,hn] with T ht hu
  intro b hb
  obtain ⟨g,hg,hs⟩ := ht b hb
  refine ⟨fun i => 4*|bitReal (b i)-g i|,fun _ => by positivity,?_,?_⟩
  · rw [← mul_sum]
    linarith
  intro a ha
  obtain ⟨r,hr⟩ := hu g hg a ha
  exact ⟨r,fun i => round_error _ (hr i)⟩

end
end Liouville.Residues.Cyclic
