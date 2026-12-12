import Liouville.TileProfile

namespace Liouville.Tile
open Finset Polynomial Collision
noncomputable section

variable {b n : ℕ} {Y W x : ℝ} {a : Fin b → Polynomial ℝ}

theorem point_horizontal (hy : 0 < Y) (ha : ∀ j, (a j).natDegree ≤ n)
    (z : Polynomial ℝ) (w : Vec b) (j : Fin b) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ n ∧
      ∀ t, q.eval (Collision.coord Y t) = (point W x Y a z t).d j - w j := by
  obtain ⟨q,hq,he⟩ := speed_poly (W:=W) (x:=x) hy (ha j)
  refine ⟨q - C (w j),(natDegree_sub_le _ _).trans (max_le hq (by simp)),?_⟩
  intro t
  rw [eval_sub,eval_C,he]
  rfl

/-- Each term in the central bracket is a product of two coordinates of
degree at most n in the normalized exponential variable. -/
theorem point_central (hy : 0 < Y) (ha : ∀ j, (a j).natDegree ≤ n)
    {z : Polynomial ℝ} (hz : z.natDegree ≤ n+n) (J : Fin b → Fin b → ℤ) (c : ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ n+n ∧ ∀ t,
      let X := point W x Y a z t
      q.eval (Collision.coord Y t) = X.z + Collision.bracket J X.a X.d/2 - c := by
  choose f hf hfe using fun i => clock_poly (W:=W) (x:=x) hy (ha i)
  choose g hg hge using fun i => speed_poly (W:=W) (x:=x) hy (ha i)
  obtain ⟨u,hu,hue⟩ := speed_poly (W:=W) (x:=x) hy hz
  let v := ∑ i, f i * ∑ j, C (liftZ (J i) j) * g j
  have hv : v.natDegree ≤ n+n := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans
    apply Nat.add_le_add (hf i)
    apply natDegree_sum_le_of_forall_le
    exact fun j _ => (natDegree_C_mul_le _ _).trans (hg j)
  refine ⟨u + C (2:ℝ)⁻¹ * v - C c,?_,?_⟩
  · apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans
      (max_le hu ((natDegree_C_mul_le _ _).trans hv))) (by simp)
  intro t
  simp only [point,v,eval_sub,eval_add,eval_mul,eval_C,eval_finset_sum,
    hfe,hge,hue,Collision.bracket,Collision.form,dotProduct,div_eq_inv_mul]

end
end Liouville.Tile
