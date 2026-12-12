import Liouville.WindowPatch
namespace Liouville.Fit
open Finset
noncomputable section
variable {m : ℕ}

theorem product_bound (hm : 0 < m) (f : Fin m → ℝ) :
    |∏ i, f i| ≤ ∑ i, |f i|^m := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image univ (fun i => |f i|) univ_nonempty
  rw [abs_prod]
  calc
    _ ≤ ∏ _ : Fin m, |f j| := prod_le_prod (fun _ _ => abs_nonneg _) hmax
    _ = |f j|^m := by simp
    _ ≤ _ := single_le_sum (f := fun i => |f i|^m) (fun _ _ => by positivity) hj

structure Cubes (m : ℕ) where
  count : ℕ
  site : Fin count → Fin m → ℕ

namespace Cubes
variable (C : Cubes m)

def value (f : Row) := (∑ j, ∏ i, f (C.site j i)) / (C.count:ℝ)

theorem bound (hm : 0 < m) (f : Row) {d : ℝ}
    (h : ∀ i, (∑ j, |f (C.site j i)|^m) / (C.count:ℝ) ≤ d) :
    C.value f ≤ m*d := by
  unfold value
  apply le_trans (b := (∑ j, ∑ i, |f (C.site j i)|^m) / (C.count:ℝ))
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun j _ => (le_abs_self _).trans (product_bound hm _)
  rw [sum_comm,sum_div]
  simpa using sum_le_sum (s := univ) fun i _ => h i

end Cubes
attribute [local instance] Layout.fj

structure LocalModel {x : ℕ} (L : Layout x) (m : ℕ) where
  cubes : L.J → Cubes m
  base : L.J → Row → ℝ
  pos : ∀ j f, 0 ≤ base j f
  add : ∀ j f g, base j f ≤ base j g + base j (f-g)
  unit : ∀ j f R, (∀ t, |f t| ≤ R) → base j f ≤ R
  identity : ∀ j f, base j f ^ m = (cubes j).value f
  test : ℕ → L.J → Set Row

namespace LocalModel
variable {x : ℕ} {L : Layout x} (D : LocalModel L m)

def tiles : Tiles m where
  J := L.J
  fj := L.fj
  μ := L.μ
  nonneg := L.pos
  mass := L.total
  base := D.base
  pos := D.pos
  add := D.add
  unit := D.unit
  test := D.test
  pairing j f g := L.avg j (fun t => f t*g t)

def Marginal (d : ℝ) := ∀ j (i : Fin m) (f : Row), (∀ n, 0 ≤ f n) →
  (∑ r, f ((D.cubes j).site r i)) / ((D.cubes j).count:ℝ) ≤ d * L.avg j f

theorem average {d : ℝ} (hd : 0 < d) (hm : 0 < m) (h : D.Marginal d) (f : Row) :
    D.tiles.total f ≤ (m*d) * power x m f := by
  let g := fun t => |f t|^m
  have hg : ∀ t, 0 ≤ g t := fun _ => by unfold g; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (L.dominated g hg) (by positivity : (0:ℝ) ≤ m*d))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  change L.μ j * D.base j f ^ m ≤ _
  rw [D.identity,mul_left_comm ((m:ℝ)*d),mul_assoc (m:ℝ)]
  exact mul_le_mul_of_nonneg_left ((D.cubes j).bound hm f (fun i => h j i g hg)) (L.pos j)

end LocalModel
end
end Liouville.Fit
