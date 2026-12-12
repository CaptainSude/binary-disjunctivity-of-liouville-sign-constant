import Liouville.CubeMarginal
namespace Liouville.Fit
open Residues Filter Finset
noncomputable section

structure WindowsModel (X : ℕ → ℕ) (T : ℕ → ℕ → Set Row) (m : ℕ) where
  order : 2 ≤ m
  layout : ∀ n, Layout (X n)
  model : ∀ n, LocalModel (layout n) m
  narrow : ∀ R e : ℝ, 0 < R → 0 < e → ∀ᶠ n in atTop,
    (layout n).width*R ≤ ((X n:ℝ)+1)*e
  unit : ∀ c n, ∀ g ∈ T c n, ∀ t, |g t| ≤ 1
  close : ∀ c η N, ∃ d, ∀ᶠ n in atTop, ∀ h, Reach (T c n) η N h → h ∈ T d n
  vertices : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, (model n).Marginal d
  inverse : ∀ R ζ : ℝ, 0 < R → 0 < ζ → ∃ c ρ, 0 < ρ ∧
    ∀ᶠ n in atTop, (model n).tiles.Inverse c R ζ ρ
  glue : ∀ c, ∃ d, ∀ᶠ n in atTop, ∀ g : (layout n).J → Row, (∀ j, g j ∈ (model n).test c j) →
    ∃ b ∈ T d n, (∀ j, ∀ i ∈ (layout n).block j, b (i+1) = g j (i+1)) ∧
      ∀ i ∈ Ico (X n) (X n^2), i ∉ (layout n).sites → b (i+1) = 0

namespace WindowsModel
variable {X : ℕ → ℕ} {T : ℕ → ℕ → Set Row} {m : ℕ} (W : WindowsModel X T m)

def scheme : Scheme X T m where
  order := W.order
  large n := (W.layout n).large
  unit := W.unit
  close := W.close
  tiles n := (W.model n).tiles
  inverse := W.inverse
  marginal := by
    obtain ⟨d,hd,hh⟩ := W.vertices
    have hm : 0 < m := lt_of_lt_of_le (by norm_num) W.order
    refine ⟨m*d,by positivity,?_⟩
    filter_upwards [hh] with n hn
    exact (W.model n).average hd hm hn
  patch := by
    intro c R e hr he
    obtain ⟨d,hd⟩ := W.glue c
    refine ⟨d,?_⟩
    filter_upwards [hd,W.narrow R e hr he] with n hn hw
    intro f hf g hg
    obtain ⟨b,hb,hin,hout⟩ := hn g hg
    exact ⟨b,hb,(W.layout n).joined hr.le he.le hw hf g b (W.unit d n b hb) hin hout⟩

end WindowsModel
end
end Liouville.Fit
