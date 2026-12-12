import Mathlib.Analysis.InnerProductSpace.Continuous
import Liouville.FirstSlice
namespace Liouville
open Filter Topology Residues
open scoped RealInnerProductSpace
noncomputable section

/-- Scalar readings of the candidate operators on bounded arrays. -/
structure ArrayModel (H E : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : ℕ → ℕ
  grows : Tendsto X atTop atTop
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  G : Set H
  dense : Dense {x | ∃ (r : ℝ) (y : H), y ∈ G ∧ x = r • y}
  v : H → ℕ → ℕ → ℝ
  bounded : ∀ x ∈ G, ∀ n t, |v x n t| ≤ 1
  short : ∀ x ∈ G, ShortBlocks a X (v x)
  stride : ∀ x ∈ G, StrideBlocks a X (v x)
  L : ℕ → H →L[ℝ] ℝ
  J : ℕ → H →L[ℝ] E
  R : ℕ → H →L[ℝ] E
  U : H →L[ℝ] H
  signVector : ℕ → E
  unit : ∀ j, ‖signVector j‖ = 1
  norm : ∀ x ∈ G, Tendsto (fun n => meanOn (X n) (fun t => v x n t ^ 2)) atTop (𝓝 (‖x‖^2))
  slice : ∀ x ∈ G, ∀ j, Tendsto (fun n => conditional a j (X n)
    (fun t => sign t * v x n t)) atTop (𝓝 (L j x))
  normJ : ∀ x ∈ G, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => v x n t ^ 2)) atTop (𝓝 (‖J j x‖^2))
  normR : ∀ x ∈ G, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => lowerOp a (X n) j (v x n) t ^ 2)) atTop (𝓝 (‖R j x‖^2))
  signJ : ∀ x ∈ G, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => sign t * v x n t)) atTop (𝓝 ⟪signVector j,J j x⟫)
  signR : ∀ x ∈ G, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => sign t * lowerOp a (X n) j (v x n) t)) atTop (𝓝 ⟪signVector j,R j x⟫)
  joint : ∀ x ∈ G, ∀ y ∈ G, Tendsto (fun n => mixedMean a (X n) (v x n) (v y n))
    atTop (𝓝 (-⟪U x,y⟫))
  pairing : ∀ x ∈ G, ∀ y ∈ G, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => lowerOp a (X n) j (v x n) t * v y n t)) atTop (𝓝 ⟪R j x,J j y⟫)

namespace ArrayModel
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : ArrayModel H E)

theorem square (hm : MertensInput) {x : H} (hx : x ∈ A.G) (j : ℕ) :
    Tendsto (fun n => conditional A.a j (A.X n) (fun t => A.v x n t ^ 2)) atTop (𝓝 (‖x‖^2)) := by
  have h := A.norm x hx
  simp only [sq] at h ⊢
  exact (A.short x hx).pair (A.short x hx) hm A.pos A.small A.grows
    (A.bounded x hx) (A.bounded x hx) j h

theorem norm_bound (hm : MertensInput) {x : H} (hx : x ∈ A.G) (j : ℕ) :
    ‖A.R j x‖ ≤ ‖x‖ := by
  have h : ‖A.R j x‖^2 ≤ ‖x‖^2 := by
    apply le_of_forall_pos_le_add
    intro ε he
    exact le_of_tendsto (A.normR x hx j) ((lower_square_bound hm A.pos A.small A.grows
      (A.bounded x hx) (A.square hm hx j) he).mono fun _ h => h.le)
  nlinarith [norm_nonneg x,norm_nonneg (A.R j x)]

theorem dense_test {s : Set H} (hs : IsClosed s)
    (h : ∀ x ∈ A.G, ∀ r : ℝ, r • x ∈ s) (x : H) : x ∈ s := by
  apply closure_minimal _ hs (A.dense x)
  rintro _ ⟨r,y,hy,rfl⟩
  exact h y hy r

theorem jensen (hm : MertensInput) (j : ℕ) (x : H) : ‖A.R j x‖ ≤ ‖x‖ := by
  apply A.dense_test (s := {y | ‖A.R j y‖ ≤ ‖y‖})
    (isClosed_le (A.R j).continuous.norm continuous_norm) _ x
  intro y hy r
  simp only [Set.mem_setOf_eq,map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (A.norm_bound hm hy j) (norm_nonneg _)

theorem iso (hm : MertensInput) (j : ℕ) (x : H) : ‖A.J j x‖ = ‖x‖ := by
  apply A.dense_test (s := {y | ‖A.J j y‖ = ‖y‖})
    (isClosed_eq (A.J j).continuous.norm continuous_norm) _ x
  intro y hy r
  have h := tendsto_nhds_unique (A.normJ y hy j) (A.square hm hy (j+1))
  have he : ‖A.J j y‖ = ‖y‖ := by nlinarith [norm_nonneg (A.J j y),norm_nonneg y]
  simp only [Set.mem_setOf_eq,map_smul,norm_smul,he]

theorem read (j : ℕ) (x : H) : ⟪A.signVector j,A.J j x⟫ = A.L (j+1) x := by
  apply A.dense_test (s := {y | ⟪A.signVector j,A.J j y⟫ = A.L (j+1) y})
    (isClosed_eq (continuous_const.inner (A.J j).continuous) (A.L (j+1)).continuous) _ x
  intro y hy r
  have h := tendsto_nhds_unique (A.signJ y hy j) (A.slice y hy (j+1))
  simp only [Set.mem_setOf_eq,map_smul,inner_smul_right,h,smul_eq_mul]

theorem down (hm : MertensInput) (j : ℕ) (x : H) :
    ⟪A.signVector j,A.R j x⟫ = A.L j x := by
  apply A.dense_test (s := {y | ⟪A.signVector j,A.R j y⟫ = A.L j y})
    (isClosed_eq (continuous_const.inner (A.R j).continuous) (A.L j).continuous) _ x
  intro y hy r
  have h := tendsto_nhds_unique (A.signR y hy j)
    (lower_sign_limit hm A.pos A.small A.grows (A.bounded y hy) (A.slice y hy j))
  simp only [Set.mem_setOf_eq,map_smul,inner_smul_right,h,smul_eq_mul]

theorem mixed (hm : MertensInput) (j : ℕ) (x y : H) :
    ⟪A.R j x,A.J j y⟫ = ⟪A.U x,y⟫ := by
  apply A.dense_test (s := {u | ⟪A.R j u,A.J j y⟫ = ⟪A.U u,y⟫})
    (isClosed_eq ((A.R j).continuous.inner continuous_const)
      (A.U.continuous.inner continuous_const)) _ x
  intro u hu r
  simp only [Set.mem_setOf_eq,map_smul,real_inner_smul_left]
  congr 1
  apply A.dense_test (s := {v | ⟪A.R j u,A.J j v⟫ = ⟪A.U u,v⟫})
    (isClosed_eq (continuous_const.inner (A.J j).continuous)
      (continuous_const.inner continuous_id)) _ y
  intro v hv s
  have h := tendsto_nhds_unique (A.pairing u hu v hv j)
    (mixed_limit hm A.pos A.small A.grows j (A.bounded u hu) (A.bounded v hv)
      (A.short u hu) (A.stride v hv) (A.joint u hu v hv))
  rw [neg_neg] at h
  simp only [Set.mem_setOf_eq,map_smul,inner_smul_right,h]

theorem first_iso (hm : MertensInput) (x : H) : ‖A.R 0 x‖ = ‖x‖ := by
  apply A.dense_test (s := {y | ‖A.R 0 y‖ = ‖y‖})
    (isClosed_eq (A.R 0).continuous.norm continuous_norm) _ x
  intro y hy r
  have h := tendsto_nhds_unique (A.normR y hy 0)
    (first_slice_limit hm A.pos A.small A.grows (A.bounded y hy) (A.square hm hy 0))
  have he : ‖A.R 0 y‖ = ‖y‖ := by nlinarith [norm_nonneg (A.R 0 y),norm_nonneg y]
  simp only [Set.mem_setOf_eq,map_smul,norm_smul,he]

end ArrayModel
end
end Liouville
