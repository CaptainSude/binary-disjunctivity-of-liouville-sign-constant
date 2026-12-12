import Liouville.Projection

/-! Conditional second moments, a common lift, and its invariant prediction.
Count index j for R and J means the slice with j+1 distinct prime divisors. -/
namespace Liouville
open scoped RealInnerProductSpace
noncomputable section

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Data from the limiting count spaces. E can hold all the slices as orthogonal summands.
The count identities, projection estimate and their realization for Liouville signs
remain analytic proof obligations. -/
structure CountModel (H E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  L : ℕ → H →ₗ[ℝ] ℝ
  J : ℕ → H →ₗ[ℝ] E
  iso : ∀ j x, ‖J j x‖ = ‖x‖
  R : ℕ → H →ₗ[ℝ] E
  jensen : ∀ j x, ‖R j x‖ ≤ ‖x‖
  signVector : ℕ → E
  unit : ∀ j, ‖signVector j‖ = 1
  read : ∀ j y, ⟪signVector j, J j y⟫ = L (j+1) y
  down : ∀ j x, ⟪signVector j, R j x⟫ = L j x
  B : H → ℝ
  second : ∀ (j : ℕ) x, ‖R j x‖^2 * ((j:ℝ)+1) = ‖x‖^2 + j * B x
  U : H → H
  mixed : ∀ j x y, ⟪R j x, J j y⟫ = ⟪U x, y⟫
  W : ℕ → Set H
  base : ∀ x, x ∈ W 0
  raw : H → E
  ordinary : H →ₗ[ℝ] E
  ordinary_iso : ∀ x, ‖ordinary x‖ = ‖x‖
  diagonal : H → ℝ
  moment : ∀ x, ‖raw x‖^2 = diagonal x + B x
  ordinary_mix : ∀ x y, ⟪raw x, ordinary y⟫ = ⟪U x, y⟫
  /-- Residual energy estimate after summing the disjoint prime groups. -/
  split : ∀ i x, x ∈ W i → ∃ y ∈ W (i+1), ‖raw x - ordinary y‖^2 ≤ diagonal x

namespace CountModel
variable (C : CountModel H E)

theorem bounded (j : ℕ) (x : H) : |C.L j x| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm (C.signVector j) (C.R j x)
  rw [C.down, C.unit, one_mul] at h
  exact h.trans (C.jensen j x)

theorem correlation (j : ℕ) (x y : H) :
    |C.L (j+1) y - C.L j x| ≤ ‖C.R j x - C.J j y‖ := by
  have h := abs_real_inner_le_norm (C.signVector j) (C.J j y - C.R j x)
  rw [inner_sub_right, C.read, C.down, C.unit, one_mul, norm_sub_rev] at h
  exact h

theorem capture (i : ℕ) (x : H) (hx : x ∈ C.W i) :
    ∃ y ∈ C.W (i+1), C.B x ≤ 2 * ⟪C.U x, y⟫ - ‖y‖^2 := by
  obtain ⟨y,hy,hs⟩ := C.split i x hx
  refine ⟨y,hy,?_⟩
  rw [norm_sub_sq_real,C.moment,C.ordinary_mix,C.ordinary_iso] at hs
  linarith

theorem contract (x : H) : ‖C.U x‖ ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm (C.R 0 x) (C.J 0 (C.U x))
  rw [C.mixed, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), C.iso] at h
  have hn := C.jensen 0 x
  nlinarith [norm_nonneg (C.U x), norm_nonneg x]

theorem energy (x : H) : C.B x ≤ ‖C.U x‖^2 := by
  obtain ⟨y,_,hy⟩ := C.capture 0 x (C.base x)
  have h := sq_nonneg ‖C.U x - y‖
  rw [norm_sub_sq_real] at h
  linarith

/-- Exact variance from the mixed moment at unbounded counts. -/
theorem variance (x : H) : C.B x = ‖C.U x‖^2 := by
  apply le_antisymm (C.energy x)
  by_contra! h
  obtain ⟨j,hj⟩ := exists_nat_gt (‖x‖^2 / (‖C.U x‖^2 - C.B x))
  have big := (div_lt_iff₀ (sub_pos.mpr h)).mp hj
  have hn := sq_nonneg ‖C.R j x - C.J j (C.U x)‖
  rw [norm_sub_sq_real, C.mixed, C.iso, real_inner_self_eq_norm_sq] at hn
  linarith [C.second j x, mul_nonneg hn (show 0 ≤ (j:ℝ)+1 by positivity),
    sq_nonneg ‖C.U x‖]

theorem exact_error (x : H) (j : ℕ) :
    ‖C.R j x - C.J j (C.U x)‖^2 * ((j:ℝ)+1) = ‖x‖^2 - ‖C.U x‖^2 := by
  have h := C.second j x
  rw [C.variance] at h
  rw [norm_sub_sq_real, C.mixed, C.iso, real_inner_self_eq_norm_sq]
  linarith

theorem common (x : H) (j : ℕ) :
    ‖C.R j x - C.J j (C.U x)‖^2 * ((j:ℝ)+1) ≤ ‖x‖^2 := by
  rw [C.exact_error]
  exact sub_le_self _ (sq_nonneg _)

theorem unique (x y : H) (hy : C.B x ≤ 2 * ⟪C.U x, y⟫ - ‖y‖^2) : C.U x = y := by
  rw [C.variance] at hy
  have h : ‖C.U x - y‖^2 ≤ 0 := by rw [norm_sub_sq_real]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem fixed_slice {v : H} (hv : C.U v = v) (j : ℕ) : C.R j v = C.J j v := by
  have h := C.exact_error v j
  rw [hv, sub_self] at h
  have h0 := (mul_eq_zero.mp h).resolve_right (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

/-- The excess above the clipping threshold vanishes at large counts. -/
theorem stable (D : Set H) (clip : H → H) (cut : ℕ → E → E)
    (inside : ∀ y, clip y ∈ D)
    (comm : ∀ j y, C.J j (clip y) = cut j (C.J j y))
    (nearest : ∀ j x, x ∈ D → ∀ z, ‖z - cut j z‖ ≤ ‖C.R j x - z‖)
    (x : H) (hx : x ∈ D) : C.U x ∈ D := by
  suffices he : C.U x = clip (C.U x) by rw [he]; exact inside _
  by_contra ne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  obtain ⟨j,hj⟩ := exists_nat_gt (‖x‖^2 / ‖C.U x - clip (C.U x)‖^2)
  have h := nearest j x hx (C.J j (C.U x))
  rw [← comm, ← map_sub, C.iso] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith [(div_lt_iff₀ (pow_pos hp 2)).mp hj, C.common x j,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (j:ℝ)+1 by positivity), pow_pos hp 2]

theorem lift (i : ℕ) (x : H) (hx : x ∈ C.W i) : C.U x ∈ C.W (i+1) := by
  obtain ⟨y,hm,hy⟩ := C.capture i x hx
  rwa [C.unique x y hy]

theorem step (x : H) (j : ℕ) :
    (C.L (j+1) (C.U x) - C.L j x)^2 * ((j:ℝ)+1) ≤ ‖x‖^2 := by
  have h := C.correlation j x (C.U x)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq
  exact le_trans (mul_le_mul_of_nonneg_right hsq (by positivity)) (C.common x j)

theorem defect (x : H) (j : ℕ) :
    (C.L (j+1) x - C.L j x)^2 ≤ 2 * ‖x‖^2 - 2 * ⟪C.U x, x⟫ := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (C.correlation j x x) 2
  rw [sq_abs, norm_sub_sq_real, C.mixed, C.iso] at h
  linarith [pow_le_pow_left₀ (norm_nonneg _) (C.jensen j x) 2]

variable [CompleteSpace H]

theorem prediction (D : Set H) (closed : IsClosed D) (conv : Convex ℝ D)
    (pres : ∀ x ∈ D, C.U x ∈ D)
    {m : ℝ} (seed : ∃ g ∈ D, ∀ j, m ≤ C.L j g) :
    ∃ v ∈ D, C.U v = v ∧ (∀ i, v ∈ C.W i) ∧ ∀ j, m ≤ C.L j v := by
  obtain ⟨v,hv,hfix,hcor⟩ := positive_fixed_in D closed conv C.L C.U C.bounded
    C.contract (fun x j _ => C.step x j) pres C.defect seed
  refine ⟨v,hv,hfix,?_,hcor⟩
  intro i
  induction i with
  | zero => exact C.base v
  | succ i ih => simpa only [hfix] using C.lift i v ih

end CountModel
end
end Liouville
