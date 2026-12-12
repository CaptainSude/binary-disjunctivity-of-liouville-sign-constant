import Liouville.ProjectedGroups
namespace Liouville.ArrayModel
open Filter Topology Residues
open scoped RealInnerProductSpace
noncomputable section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : ArrayModel H E)

/-- Ordinary scalar readings and the prime subgrid splitting. -/
structure Extension where
  space : ℕ → Submodule ℝ H
  closed : ∀ i, IsClosed (space i : Set H)
  base : ∀ x, x ∈ space 0
  source : ℕ → Set H
  bounded : ∀ i, source i ⊆ A.G
  dense : ∀ i, (space i : Set H) ⊆ closure {z | ∃ (r : ℝ) (y : H), y ∈ source i ∧ z = r • y}
  raw : H →L[ℝ] E
  ordinary : H →L[ℝ] E
  ordinary_read : ∀ x ∈ A.G, Tendsto (fun n => meanOn (A.X n) (fun t => A.v x n t ^ 2))
    atTop (𝓝 (‖ordinary x‖^2))
  raw_read : ∀ x ∈ A.G, Tendsto (fun n => meanOn (A.X n)
    (fun t => (rawLift A.a (A.X n) (A.v x n) t)^2)) atTop (𝓝 (‖raw x‖^2))
  pair_read : ∀ x ∈ A.G, ∀ y ∈ A.G, Tendsto (fun n => meanOn (A.X n)
    (fun t => rawLift A.a (A.X n) (A.v x n) t * A.v y n t)) atTop (𝓝 ⟪raw x,ordinary y⟫)
  groups : ∀ i x, x ∈ source i → A.ProjectedGroups x (raw x) (space (i+1)) ordinary

variable {A} (T : Extension A)

def Extension.W (i : ℕ) : Set H := T.space i

theorem Extension.ordinary_iso (x : H) : ‖T.ordinary x‖ = ‖x‖ := by
  apply A.dense_test (s := {y | ‖T.ordinary y‖ = ‖y‖})
    (isClosed_eq T.ordinary.continuous.norm continuous_norm) _ x
  intro y hy r
  have h := tendsto_nhds_unique (T.ordinary_read y hy) (A.norm y hy)
  have he : ‖T.ordinary y‖ = ‖y‖ := by nlinarith [norm_nonneg (T.ordinary y),norm_nonneg y]
  simp only [Set.mem_setOf_eq,map_smul,norm_smul,he]

theorem Extension.moment (hm : MertensInput) (x : H) :
    ‖T.raw x‖^2 = ‖x‖^2 / Real.log 2 + A.quadratic x := by
  have hc : Continuous A.quadratic :=
    (continuous_const.mul ((A.R 1).continuous.norm.pow 2)).sub (continuous_norm.pow 2)
  apply A.dense_test (s := {y | ‖T.raw y‖^2 = ‖y‖^2 / Real.log 2 + A.quadratic y})
    (isClosed_eq (T.raw.continuous.norm.pow 2)
      (((continuous_norm.pow 2).div_const _).add hc)) _ x
  intro y hy r
  have h := tendsto_nhds_unique (T.raw_read y hy) (A.raw_norm_limit hm hy)
  unfold quadratic at *
  simp only [Set.mem_setOf_eq,map_smul,norm_smul,mul_pow]
  rw [h]
  ring

theorem Extension.ordinary_mix (hm : MertensInput) (x y : H) :
    ⟪T.raw x,T.ordinary y⟫ = ⟪A.U x,y⟫ := by
  apply A.dense_test (s := {u | ⟪T.raw u,T.ordinary y⟫ = ⟪A.U u,y⟫})
    (isClosed_eq (T.raw.continuous.inner continuous_const)
      (A.U.continuous.inner continuous_const)) _ x
  intro u hu r
  simp only [Set.mem_setOf_eq,map_smul,real_inner_smul_left]
  congr 1
  apply A.dense_test (s := {v | ⟪T.raw u,T.ordinary v⟫ = ⟪A.U u,v⟫})
    (isClosed_eq (continuous_const.inner T.ordinary.continuous)
      (continuous_const.inner continuous_id)) _ y
  intro v hv s
  have h := tendsto_nhds_unique (T.pair_read u hu v hv)
    (raw_mixed_limit hm A.pos A.small A.grows (A.bounded u hu) (A.bounded v hv)
      (A.joint u hu v hv))
  rw [neg_neg] at h
  simp only [Set.mem_setOf_eq,map_smul,inner_smul_right,h]

variable [CompleteSpace H]

theorem Extension.split (hm : MertensInput) (i : ℕ) (x : H) (hx : x ∈ T.W i) :
    ∃ y ∈ T.W (i+1), ‖T.raw x - T.ordinary y‖^2 ≤ ‖x‖^2 / Real.log 2 := by
  let P : HilbertCut H E := ⟨T.space (i+1),T.closed _,T.ordinary,T.ordinary_iso⟩
  exact ⟨P.proj (T.raw x),P.mem _,A.extend_projection hm T.raw P (T.source i)
    (T.bounded i) (T.groups i) (T.dense i hx)⟩

def Extension.counts (hm : MertensInput) : CountModel H E where
  L j := (A.L j).toLinearMap
  J j := (A.J j).toLinearMap
  R j := (A.R j).toLinearMap
  U := A.U
  signVector := A.signVector
  unit := A.unit
  iso := A.iso hm
  jensen := A.jensen hm
  read := A.read
  down := A.down hm
  mixed := A.mixed hm
  B := A.quadratic
  second := A.full_second hm
  W := T.W
  base := T.base
  raw := T.raw
  ordinary := T.ordinary.toLinearMap
  ordinary_iso := T.ordinary_iso
  diagonal := fun x => ‖x‖^2 / Real.log 2
  moment := T.moment hm
  ordinary_mix := T.ordinary_mix hm
  split := T.split hm

end
end Liouville.ArrayModel
