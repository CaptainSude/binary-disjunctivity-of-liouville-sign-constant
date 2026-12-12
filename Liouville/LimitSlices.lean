import Liouville.LimitRepresentatives
import Liouville.ArrayModel
import Liouville.HilbertCut
namespace Liouville
open Filter Topology Residues
open scoped RealInnerProductSpace
noncomputable section

theorem pullback_iso {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : H →L[ℝ] E) (hj : ∀ x, ‖J x‖ = ‖x‖) :
    ∃ T : E →L[ℝ] H, ∀ u x, ⟪T u,x⟫ = ⟪u,J x⟫ := by
  let P : HilbertCut H E := ⟨⊤,by simp,J,hj⟩
  let T : E →L[ℝ] H :=
    { toFun := P.proj
      map_add' := by
        intro x y
        apply P.unique (P.space.add_mem (P.mem x) (P.mem y))
        intro z hz
        rw [map_add,add_sub_add_comm,inner_add_left,P.orth _ hz,P.orth _ hz,add_zero]
      map_smul' := P.proj_smul
      cont := P.continuous_proj }
  let I : H →ₗᵢ[ℝ] E := ⟨J.toLinearMap,hj⟩
  refine ⟨T,fun u x => ?_⟩
  have he := P.orth u (z := x) (by simp [P])
  rw [inner_sub_left] at he
  exact (I.inner_map_map (T u) x).symm.trans (sub_eq_zero.mp he).symm

variable {V E : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure SliceData (V E : Type) [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : ℕ → ℕ
  grows : Tendsto X atTop atTop
  large : ∀ n, 2 ≤ X n
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  B : Set V
  scale : ∀ x : V, ∃ r : ℝ, ∃ y ∈ B, x = r • y
  seed : V
  member : seed ∈ B
  v : V →ₗ[ℝ] (ℕ → ℕ → ℝ)
  bounded : ∀ x ∈ B, ∀ n t, |v x n t| ≤ 1
  short : ∀ x ∈ B, ShortBlocks a X (v x)
  stride : ∀ x ∈ B, StrideBlocks a X (v x)
  q : V → V → ℝ
  gram_limit : ∀ x y, Tendsto (gram X v x y) atTop (𝓝 (q x y))
  corr : V → ℝ
  ordinary : ∀ x, Tendsto (fun n => meanOn (X n) (fun t => sign t * v x n t))
    atTop (𝓝 (corr x))
  J : ℕ → V →ₗ[ℝ] E
  R : ℕ → V →ₗ[ℝ] E
  s : ℕ → E
  unit : ∀ j, ‖s j‖ = 1
  slice : ∀ x ∈ B, ∀ j, ∃ l, Tendsto (fun n => conditional a j (X n)
    (fun t => sign t * v x n t)) atTop (𝓝 l)
  normJ : ∀ x ∈ B, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => v x n t ^ 2)) atTop (𝓝 (‖J j x‖^2))
  normR : ∀ x ∈ B, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => lowerOp a (X n) j (v x n) t ^ 2)) atTop (𝓝 (‖R j x‖^2))
  signJ : ∀ x ∈ B, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => sign t * v x n t)) atTop (𝓝 ⟪s j,J j x⟫)
  signR : ∀ x ∈ B, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => sign t * lowerOp a (X n) j (v x n) t)) atTop (𝓝 ⟪s j,R j x⟫)
  joint : ∀ x ∈ B, ∀ y ∈ B, ∃ b, Tendsto (fun n => mixedMean a (X n) (v x n) (v y n))
    atTop (𝓝 b)
  pairing : ∀ x ∈ B, ∀ y ∈ B, ∀ j, Tendsto (fun n => conditional a (j+1) (X n)
    (fun t => lowerOp a (X n) j (v x n) t * v y n t)) atTop (𝓝 ⟪R j x,J j y⟫)

namespace SliceData
variable (D : SliceData V E)

def S := realizeGram D.gram_limit

def reps := D.S.select D.B D.member

theorem norm (x : V) : Tendsto (fun n => meanOn (D.X n) (fun t => D.v x n t^2))
    atTop (𝓝 (‖D.S.inc x‖^2)) := by
  rw [D.S.square]
  simpa only [sq] using D.gram_limit x x

theorem square (hm : MertensInput) {x : V} (hx : x ∈ D.B) (j : ℕ) :
    Tendsto (fun n => conditional D.a j (D.X n) (fun t => D.v x n t ^ 2))
      atTop (𝓝 (‖D.S.inc x‖^2)) := by
  have h := D.norm x
  simp only [sq] at h ⊢
  exact (D.short x hx).pair (D.short x hx) hm D.pos D.small D.grows
    (D.bounded x hx) (D.bounded x hx) j h

theorem iso (hm : MertensInput) (j : ℕ) (x : V) : ‖D.J j x‖ = ‖D.S.inc x‖ := by
  obtain ⟨r,y,hy,rfl⟩ := D.scale x
  have h := tendsto_nhds_unique (D.normJ y hy j) (D.square hm hy (j+1))
  simp only [map_smul,norm_smul]
  rw [show ‖D.J j y‖ = ‖D.S.inc y‖ by nlinarith [norm_nonneg (D.J j y), norm_nonneg (D.S.inc y)]]

theorem contraction (hm : MertensInput) (j : ℕ) (x : V) : ‖D.R j x‖ ≤ ‖D.S.inc x‖ := by
  obtain ⟨r,y,hy,rfl⟩ := D.scale x
  have h : ‖D.R j y‖^2 ≤ ‖D.S.inc y‖^2 := by
    apply le_of_forall_pos_le_add
    intro ε he
    exact le_of_tendsto (D.normR y hy j) ((lower_square_bound hm D.pos D.small D.grows
      (D.bounded y hy) (D.square hm hy j) he).mono fun _ h => h.le)
  simp only [map_smul,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [norm_nonneg (D.S.inc y)]

end SliceData
end
end Liouville
