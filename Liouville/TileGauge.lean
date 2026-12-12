import Liouville.FitTransfer
namespace Liouville.Fit
open Residues OrbitPredictor Finset Filter
noncomputable section

structure Tiles (m : ℕ) where
  J : Type
  [fj : Fintype J]
  μ : J → ℝ
  nonneg : ∀ j, 0 ≤ μ j
  mass : ∑ j, μ j ≤ 1
  base : J → Row → ℝ
  pos : ∀ j f, 0 ≤ base j f
  add : ∀ j f g, base j f ≤ base j g + base j (f-g)
  unit : ∀ j f R, (∀ t, |f t| ≤ R) → base j f ≤ R
  test : ℕ → J → Set Row
  pairing : J → Row → Row → ℝ

attribute [local instance] Tiles.fj
namespace Tiles
variable {m : ℕ} (S : Tiles m)

def total (f : Row) := ∑ j, S.μ j * S.base j f ^ m

theorem stability (f g : Row) : S.total f ≤ 2^m * (S.total g + S.total (f-g)) := by
  unfold total
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (S.nonneg j)
  let a := S.base j g
  let b := S.base j (f-g)
  have h : S.base j f ≤ 2 * max a b := (S.add j f g).trans (by
    change a+b ≤ _
    linarith [le_max_left a b,le_max_right a b])
  apply (pow_le_pow_left₀ (S.pos j f) h m).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total a b with he|he
  · rw [max_eq_right he]
    exact le_add_of_nonneg_left (pow_nonneg (S.pos _ _) _)
  rw [max_eq_left he]
  exact le_add_of_nonneg_right (pow_nonneg (S.pos _ _) _)

def Inverse (c : ℕ) (R ζ ρ : ℝ) :=
  ∀ f : Row, (∀ t, |f t| ≤ R) → ∀ j, ∃ g ∈ S.test c j,
    0 ≤ S.pairing j f g ∧ (ζ < S.base j f ^ m → ρ ≤ S.pairing j f g)

def Patch (c x : ℕ) (T : Set Row) (R e : ℝ) :=
  ∀ f : Row, (∀ t, |f t| ≤ R) → ∀ g : S.J → Row, (∀ j, g j ∈ S.test c j) →
    ∃ b ∈ T, ∑ j, S.μ j * S.pairing j f (g j) ≤ score x f b + e

theorem aggregate {c x : ℕ} {R ζ ρ e : ℝ} {T : Set Row}
    (hr : 0 < R) (hz : 0 < ζ) (hp : 0 < ρ)
    (hi : S.Inverse c R ζ ρ) (ha : S.Patch c x T R e)
    {f : Row} (hf : ∀ t, |f t| ≤ R)
    (ht : ∀ b ∈ T, score x f b < e) :
    S.total f ≤ ζ + R^m/ρ * (e+e) := by
  choose g hg hn h using hi f hf
  obtain ⟨b,hb,he⟩ := ha f hf g hg
  have hd (j : S.J) : S.base j f ^ m ≤ ζ + R^m/ρ * S.pairing j f (g j) := by
    by_cases hj : S.base j f ^ m ≤ ζ
    · exact hj.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hn j)))
    have hl := mul_le_mul_of_nonneg_left (h j (lt_of_not_ge hj)) (by positivity : 0 ≤ R^m/ρ)
    rw [div_mul_cancel₀ _ hp.ne'] at hl
    exact (pow_le_pow_left₀ (S.pos j f) (S.unit j f R hf) m).trans
      (hl.trans (le_add_of_nonneg_left hz.le))
  apply (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hd j) (S.nonneg j)).trans
  simp only [mul_add,sum_add_distrib,← sum_mul]
  apply add_le_add (mul_le_of_le_one_left hz.le S.mass)
  simp_rw [mul_left_comm (S.μ _) (R^m/ρ),← mul_sum]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (he.trans (add_le_add (ht b hb).le le_rfl)) (by positivity)

end Tiles
end
end Liouville.Fit
