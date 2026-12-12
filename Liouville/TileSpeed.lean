import Liouville.TileJet
namespace Liouville.Tile
open Finset Filter Polynomial
noncomputable section

theorem speed_deriv (W x Y : ℝ) (p : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun s => p.eval (clock W x Y s)) (speed W x Y p t) t := by
  rw [speed,euler,eval_mul,eval_X,mul_comm,mul_div_assoc]
  exact log_deriv p W x Y t

variable {W x Y : ℝ} {p : Polynomial ℝ} {n : ℕ}

/-- The clock becomes affine in the normalized exponential coordinate. -/
theorem clock_poly (hy : 0 < Y) (hp : p.natDegree ≤ n) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ n ∧
      ∀ t, q.eval (Collision.coord Y t) = p.eval (clock W x Y t) := by
  let g : Polynomial ℝ := C (W*x) * (1 + C Y⁻¹ * X)
  have hg : g.natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · simp
    exact (natDegree_C_mul_le _ _).trans natDegree_X.le
  refine ⟨p.comp g,natDegree_comp_le.trans ((Nat.mul_le_mul hp hg).trans (Nat.mul_one _).le),?_⟩
  intro t
  rw [eval_comp]
  congr 1
  simp only [g,eval_mul,eval_add,eval_C,eval_one,eval_X,Collision.coord,clock]
  rw [← mul_assoc Y⁻¹,inv_mul_cancel₀ hy.ne',one_mul,add_sub_cancel]

theorem speed_poly (hy : 0 < Y) (hp : p.natDegree ≤ n) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ n ∧
      ∀ t, q.eval (Collision.coord Y t) = speed W x Y p t := by
  obtain ⟨q,hq,he⟩ := clock_poly (W:=W) (x:=x) hy (degree_euler hp)
  refine ⟨C Y⁻¹ * q,(natDegree_C_mul_le _ _).trans hq,?_⟩
  intro t
  rw [eval_mul,eval_C,he,speed,div_eq_inv_mul]

theorem clock_bound {R u y t : ℝ}
    (hw : 0 < W) (hW : W ≤ 2*R) (hu : 0 < u) (hU : u ≤ 2*y)
    (hy : 1 ≤ y) (hY : y ≤ Y) (ht : |t| ≤ 1/5) :
    |clock W u y t| ≤ 16*R*Y := by
  have hp : 0 < y := by linarith
  have hr : 0 < R := by linarith
  have hY' := hp.trans_le hY
  have he := (Collision.exp_box hp (by linarith : 2*(1/5) ≤ y) ht).2
  rw [clock,abs_of_pos (by positivity)]
  calc
    _ ≤ (2*R)*(2*Y)*2 := by gcongr; linarith
    _ ≤ 16*R*Y := by linarith only [mul_pos hr hY']

theorem clock_lip {H t s : ℝ}
    (h : ∀ u : ℝ, |u| ≤ 1/5 → |speed W x Y p u| ≤ H)
    (ht : |t| ≤ 1/5) (hs : |s| ≤ 1/5) :
    |p.eval (clock W x Y t) - p.eval (clock W x Y s)| ≤ H*|t-s| := by
  have hb (u : ℝ) (hu : u ∈ Set.Icc (-(1/5)) (1/5 : ℝ)) :
      ‖speed W x Y p u‖ ≤ H := by
    rw [Real.norm_eq_abs]
    exact h u (abs_le.mpr hu)
  have hm := (convex_Icc (-(1/5)) (1/5 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => p.eval (clock W x Y u)) (f' := speed W x Y p)
    (fun u _ => (speed_deriv _ _ _ _ _).hasDerivWithinAt)
    hb (abs_le.mp hs) (abs_le.mp ht)
  simpa only [Real.norm_eq_abs] using hm

theorem speed_le {H t : ℝ} (hy : 1 ≤ Y)
    (h : |(euler p).eval (clock W x Y t)| ≤ H) : |speed W x Y p t| ≤ H := by
  rw [speed,abs_div,abs_of_nonneg (zero_le_one.trans hy)]
  exact (div_le_self (abs_nonneg _) hy).trans h

theorem speed_lip {H t s : ℝ} (hy : 1 ≤ Y)
    (h : ∀ u : ℝ, |u| ≤ 1/5 → |speed W x Y (euler p) u| ≤ H)
    (ht : |t| ≤ 1/5) (hs : |s| ≤ 1/5) :
    |speed W x Y p t - speed W x Y p s| ≤ H*|t-s| := by
  rw [speed,speed,← sub_div,abs_div,abs_of_nonneg (zero_le_one.trans hy)]
  exact (div_le_self (abs_nonneg _) hy).trans (clock_lip h ht hs)

section
variable {Y R : ℕ → ℕ} {α : Type} {V : ℕ → Finset α} {a : Coeff.Field α} {d : ℕ}

theorem speed_control (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hr : Coeff.Huge Y R) (hl : Coeff.Level V d a) (hc : Coeff.Controlled Y R V a) :
    ∃ B : ℕ, ∀ᶠ i in atTop, ∀ x ∈ V i, ∀ W u y t s : ℝ,
      0 < W → W ≤ 2*R i → 0 < u → u ≤ 2*y → 1 ≤ y → y ≤ Y i →
      |t| ≤ 1/5 → |s| ≤ 1/5 →
      let p := a i x
      let H := (Y i:ℝ)^B
      |p.eval (clock W u y t)| ≤ H ∧ |speed W u y p t| ≤ H ∧
      |p.eval (clock W u y t) - p.eval (clock W u y s)| ≤ H*|t-s| ∧
      |speed W u y p t - speed W u y p s| ≤ H*|t-s| := by
  obtain ⟨B,hB⟩ := growth hy hr hl hc
  refine ⟨B,?_⟩
  filter_upwards [hB] with i hi x hx W u y t s hw hW hu hU hy' hY ht hs
  have hb (v : ℝ) (hv : |v| ≤ 1/5) :=
    hi x hx _ (clock_bound hw hW hu hU hy' hY hv)
  exact ⟨(hb t ht).1,speed_le hy' (hb t ht).2.1,
    clock_lip (fun v hv => speed_le hy' (hb v hv).2.1) ht hs,
    speed_lip hy' (fun v hv => speed_le hy' (hb v hv).2.2) ht hs⟩

end
end
end Liouville.Tile
