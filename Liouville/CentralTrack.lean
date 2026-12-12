import Liouville.CentralForm
namespace Liouville.Collision
open Finset Polynomial
noncomputable section
variable {A : Mesh} {v : Fin A.V} {x b n : ℕ} {K r R : ℝ} {w : Fin b → ℝ}

structure Axis (A : Mesh) (v : Fin A.V) (x b n : ℕ) (K : ℝ) (w : Fin b → ℝ) where
  a : ℝ → Fin b → ℝ
  d : ℝ → Fin b → ℝ
  diff : ∀ j t, HasDerivAt (fun s => a s j) (d t j) t
  horizontal : ∀ j, ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ t, q.eval (coord A.Y t) = d t j - w j
  small : ∀ i ∈ A.pieces v x, ∀ j, |d ((A.cells x).left i) j - w j| ≤ K

theorem Axis.linear (D : Axis A v x b n K w) (hk : 0 ≤ K)
    (hctl : A.Controlled v x n r R) {t s : ℝ} (ht : |t| ≤ R) (hs : |s| ≤ R)
    (j : Fin b) : |(D.a t - D.a s - (t-s) • w) j| ≤ uniformCost r R K n * |t-s| := by
  obtain ⟨q,hq,he⟩ := D.horizontal j
  have hb (i) (hi : i ∈ A.pieces v x) :
      |q.eval (coord A.Y ((A.cells x).left i))| ≤ K := by
    rw [he]
    exact D.small i hi j
  let f := fun t => D.a t j - t*w j
  have hd (u : ℝ) : HasDerivAt f (D.d u j - w j) u := by
    simpa only [one_mul,id_eq] using (D.diff j u).sub ((hasDerivAt_id u).mul_const (w j))
  have hu (u : ℝ) (h : u ∈ Set.Icc (-R) R) : ‖D.d u j-w j‖ ≤ uniformCost r R K n := by
    rw [Real.norm_eq_abs,← he]
    exact (hctl q K hk hq hb u t (abs_le.mpr h) ht).1
  have hm := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun u => D.d u j - w j) (fun u _ => (hd u).hasDerivWithinAt)
    hu (abs_le.mp hs) (abs_le.mp ht)
  simp only [Real.norm_eq_abs,f] at hm
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply le_trans _ hm
  exact le_of_eq (by congr 1; ring)

theorem Central.linear (D : Central A v x b n K w) (hx : x ∈ A.S) (hk : 0 ≤ K)
    (hctl : A.Controlled v x n r R) {t s : ℝ} (ht : |t| ≤ R) (hs : |s| ≤ R)
    (j : Fin b) : |(D.a t - D.a s - (t-s) • w) j| ≤ uniformCost r R K n * |t-s| := by
  let P : Axis A v x b n K w := ⟨D.a,D.d,D.diff,D.horizontal,fun i hi =>
    (D.normalized i hi _ ⟨le_rfl,((A.cells x).positive i (A.valid v x hx hi)).le⟩).2.1⟩
  exact P.linear hk hctl ht hs j

end
end Liouville.Collision
