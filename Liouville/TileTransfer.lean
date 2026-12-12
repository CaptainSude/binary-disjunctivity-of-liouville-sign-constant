import Liouville.TileGauge
namespace Liouville.Fit
open Residues OrbitPredictor Filter
noncomputable section

structure Scheme (X : ℕ → ℕ) (T : ℕ → ℕ → Set Row) (m : ℕ) where
  order : 2 ≤ m
  large : ∀ n, 2 ≤ X n
  unit : ∀ c n, ∀ g ∈ T c n, ∀ t, |g t| ≤ 1
  close : ∀ c η N, ∃ d, ∀ᶠ n in atTop, ∀ h, Reach (T c n) η N h → h ∈ T d n
  tiles : ℕ → Tiles m
  marginal : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ f,
    (tiles n).total f ≤ D * power (X n) m f
  inverse : ∀ R ζ : ℝ, 0 < R → 0 < ζ → ∃ c ρ, 0 < ρ ∧
    ∀ᶠ n in atTop, (tiles n).Inverse c R ζ ρ
  patch : ∀ c R e, 0 < R → 0 < e → ∃ d,
    ∀ᶠ n in atTop, (tiles n).Patch c (X n) (T d n) R e

namespace Scheme
variable {X : ℕ → ℕ} {T : ℕ → ℕ → Set Row} {m : ℕ} (S : Scheme X T m)

theorem bounded {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∃ c e, 0 < e ∧ ∀ᶠ n in atTop, ∀ f, (∀ t, |f t| ≤ R) →
      (∀ g ∈ T c n, score (X n) f g < e) → (S.tiles n).total f ≤ ε := by
  obtain ⟨c,ρ,hp,hi⟩ := S.inverse R (ε/2) hr (half_pos he)
  let e := ε/4 / (R^m/ρ)
  have h : 0 < e := by unfold e; positivity
  obtain ⟨d,hd⟩ := S.patch c R e hr h
  refine ⟨d,e,h,?_⟩
  filter_upwards [hi,hd] with n hn hn'
  intro f hf ht
  apply ((S.tiles n).aggregate hr (half_pos he) hp hn hn' hf ht).trans
  have ht' : R^m/ρ*e = ε/4 := mul_div_cancel₀ _ (by positivity)
  rw [mul_add,ht']
  linarith

theorem unbounded {q : ℕ} (hq : m < q) (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ d δ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ f, power (X n) q f ≤ A →
      (∀ h ∈ T d n, score (X n) f h < δ) → (S.tiles n).total f ≤ ε := by
  obtain ⟨D,hD,hm⟩ := S.marginal
  let a := ε/2^m/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨R,δ,hr,hd,h⟩ := transfer S.order hq A (div_pos ha hD)
  obtain ⟨c,e,hp,hc⟩ := S.bounded (mul_pos hr (by norm_num : (0:ℝ)<2)) ha
  obtain ⟨N,hn⟩ := h (e/R) (div_pos hp hr)
  obtain ⟨d,hl⟩ := S.close c (e/R) N
  refine ⟨d,δ,hd,?_⟩
  filter_upwards [hm,hc,hl] with n h₁ h₂ h₃
  intro f hf ht
  have hx : 0 < mass (X n) (X n ^ 2) := by linarith [harm_lower (S.large n)]
  obtain ⟨b,hb,hb',hs⟩ := hn _ hx _ (S.unit c n) f hf (fun g hg => (ht g (h₃ g hg)).le)
  rw [mul_div_cancel₀ _ hr.ne'] at hs
  have ha' := (h₁ _).trans ((le_div_iff₀' hD).mp hb')
  apply ((S.tiles n).stability f b).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (h₂ b hb hs) ha') (by positivity : 0 ≤ (2:ℝ)^m)).trans
  unfold a
  rw [add_halves,mul_div_cancel₀ _ (by positivity)]

end Scheme
end
end Liouville.Fit
