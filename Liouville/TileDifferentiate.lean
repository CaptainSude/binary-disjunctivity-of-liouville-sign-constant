import Liouville.TileProfile
namespace Liouville.Tile
open Finset Collision
noncomputable section

private theorem deriv_form {b : ℕ} (J : Fin b → Fin b → ℤ)
    {t : ℝ} {y : ℝ → Vec b} {dy : Vec b}
    (hy : ∀ j, HasDerivAt (fun r => y r j) (dy j) t) (i : Fin b) :
    HasDerivAt (fun r => form J (y r) i) (form J dy i) t :=
  HasDerivAt.fun_sum (u:=univ) (A:=fun j r => liftZ (J i) j * y r j)
    (A':=fun j => liftZ (J i) j * dy j) (fun j _ => (hy j).const_mul _)

private theorem deriv_bracket {b : ℕ} (J : Fin b → Fin b → ℤ)
    {t : ℝ} {a y : ℝ → Vec b} {da dy : Vec b}
    (ha : ∀ j, HasDerivAt (fun r => a r j) (da j) t)
    (hy : ∀ j, HasDerivAt (fun r => y r j) (dy j) t) :
    HasDerivAt (fun r => bracket J (a r) (y r))
      (bracket J da (y t) + bracket J (a t) dy) t := by
  unfold bracket dotProduct
  rw [← sum_add_distrib]
  exact HasDerivAt.fun_sum (u:=univ) (A:=fun j r => a r j * form J (y r) j)
    (A':=fun j => da j * form J (y t) j + a t j * form J dy j)
    (fun j _ => (ha j).fun_mul (deriv_form J hy j))

/-- Differentiating the coordinate identities leaves the derivative
of the varying correction and eliminates the constant central shift. -/
theorem differentiate {b m : ℕ} (J : Fin b → Fin b → ℤ) {K t : ℝ}
    {x y a : ℝ → Vec b} {u v z : ℝ → ℝ} {g : Vec b} {c : ℝ}
    (X Z : Jet b) {d : Vec b} {w : ℝ}
    (hx : X.a = x t) (hy : Z.a = y t)
    (hdx : ∀ j, HasDerivAt (fun r => x r j) (X.d j) t)
    (hdy : ∀ j, HasDerivAt (fun r => y r j) (Z.d j) t)
    (hdu : HasDerivAt u X.z t) (hdv : HasDerivAt v Z.z t)
    (hda : ∀ j, HasDerivAt (fun r => a r j) (d j) t) (hdz : HasDerivAt z w t)
    (ha : ∀ j, |a t j| ≤ K) (hd : ∀ j, |d j| ≤ K)
    (hg : ∀ j, Coeff.Near m 0 (g j)) (hw : |w| ≤ K)
    (h₁ : ∀ r, x r = a r + y r + g)
    (h₂ : ∀ r, u r = c + z r + v r + bracket J (a r) (y r)/2 +
      bracket J (a r + y r) g/2) : Related J m K X Z := by
  have hh (j) := (hda j).fun_add (hdy j)
  have he : X.d = d + Z.d := by
    funext j
    have hj := hdx j
    simp only [h₁,Pi.add_apply] at hj
    exact hj.unique ((hh j).add_const (g j))
  have hr : HasDerivAt (fun r => bracket J (a r + y r) g)
      (bracket J (d + Z.d) g) t :=
    HasDerivAt.fun_sum (u:=univ) (A:=fun j r => (a r + y r) j * form J g j)
      (A':=fun j => (d + Z.d) j * form J g j) (fun j _ => (hh j).mul_const _)
  refine ⟨a t,d,g,w,ha,hd,hg,hw,by rw [hx,hy,h₁],he,?_⟩
  rw [hy,he]
  rw [funext h₂] at hdu
  exact hdu.unique ((((hdz.const_add c).fun_add hdv).fun_add
    ((deriv_bracket J hda hdy).div_const 2)).fun_add (hr.div_const 2))

end
end Liouville.Tile
