import Liouville.ScalarData
import Liouville.SliceBridge
namespace Liouville
open Filter Topology Residues Windows
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Re-select the generator as the seed so its exact array occurs in the model. -/
theorem SliceData.raw_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (D : SliceData V E) (hm : MertensInput) {x : V} (hx : x ∈ D.B) :
    ∃ c, Tendsto (fun n => meanOn (D.X n) (fun t => rawLift D.a (D.X n) (D.v x n) t ^ 2))
      atTop (𝓝 c) ∧ c ≤ ((Real.log 2)⁻¹+1)*‖D.S.inc x‖^2 := by
  let F : SliceData V E := {D with seed := x, member := hx}
  let A := F.model hm (F.operators hm)
  let y := F.S.inc F.seed
  have hy : y ∈ A.G := ⟨F.seed,F.member,rfl⟩
  have hv : A.v y = D.v x := F.seed_read (F.operators hm) hm
  have h := A.raw_norm_limit hm hy
  rw [hv] at h
  refine ⟨_,h,?_⟩
  change ‖y‖^2 / Real.log 2 + A.quadratic y ≤ ((Real.log 2)⁻¹+1)*‖y‖^2
  rw [ArrayModel.quadratic,div_eq_mul_inv]
  nlinarith [A.jensen hm 1 y,norm_nonneg (A.R 1 y)]

namespace ScalarData
variable (D : ScalarData V) (hm : MertensInput)

def world : SliceWorld := ⟨V,D.W.space.H,D.slices hm⟩

def plain := D.lift D.v fun x _ =>
  D.W.mem_of_limit ((D.slices hm).norm x)

def prime := D.lift ((D.W.raw D.a).comp D.v) fun _ hx =>
  D.W.mem_of_limit (((D.slices hm).raw_bound hm hx).choose_spec.1)

theorem plain_iso (x : V) :
    ‖D.W.space.inc (D.plain hm x)‖ = ‖(D.slices hm).S.inc x‖ := by
  have he : ‖D.W.space.inc (D.plain hm x)‖^2 = ‖(D.slices hm).S.inc x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    apply D.W.inner_limit
    apply ((D.slices hm).norm x).congr
    intro n
    simp only [sq]
    rfl
  nlinarith [norm_nonneg (D.W.space.inc (D.plain hm x)),norm_nonneg ((D.slices hm).S.inc x)]

theorem prime_bound (x : V) :
    ‖D.W.space.inc (D.prime hm x)‖ ≤
      Real.sqrt ((Real.log 2)⁻¹+1) * ‖(D.slices hm).S.inc x‖ := by
  obtain ⟨r,y,hy,rfl⟩ := D.scale x
  simp only [map_smul,norm_smul]
  rw [mul_left_comm (Real.sqrt _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  obtain ⟨c,h,hb⟩ := (D.slices hm).raw_bound hm hy
  have he : ‖D.W.space.inc (D.prime hm y)‖^2 = c := by
    rw [← real_inner_self_eq_norm_sq]
    apply D.W.inner_limit
    apply h.congr
    intro n
    simp only [sq]
    rfl
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,mul_pow,Real.sq_sqrt (by positivity)]
  exact hb

def embed := ((D.slices hm).S.extend (D.W.space.inc.comp (D.plain hm)) 1
  (fun x => by rw [LinearMap.comp_apply,one_mul,D.plain_iso])).choose

def raw := ((D.slices hm).S.extend (D.W.space.inc.comp (D.prime hm))
  (Real.sqrt ((Real.log 2)⁻¹+1)) (D.prime_bound hm)).choose

theorem ordinary_inc (x : V) :
    D.embed hm ((D.slices hm).S.inc x) = D.W.space.inc (D.plain hm x) :=
  ((D.slices hm).S.extend (D.W.space.inc.comp (D.plain hm)) 1
    (fun y => by rw [LinearMap.comp_apply,one_mul,D.plain_iso])).choose_spec.1 x

theorem raw_inc (x : V) :
    D.raw hm ((D.slices hm).S.inc x) = D.W.space.inc (D.prime hm x) :=
  ((D.slices hm).S.extend (D.W.space.inc.comp (D.prime hm))
    (Real.sqrt ((Real.log 2)⁻¹+1)) (D.prime_bound hm)).choose_spec.1 x

def A := (D.slices hm).model hm ((D.slices hm).operators hm)

theorem plain_read {x : (D.slices hm).S.H} (hx : x ∈ (D.A hm).G) :
    Tendsto (fun n => meanOn (D.W.X n) (fun t => (D.A hm).v x n t ^ 2))
      atTop (𝓝 (‖D.embed hm x‖^2)) := by
  have h := (D.A hm).norm x hx
  obtain ⟨y,_,rfl⟩ := hx
  rw [D.ordinary_inc,D.plain_iso]
  exact h

theorem raw_read {x : (D.slices hm).S.H} (hx : x ∈ (D.A hm).G) :
    Tendsto (fun n => meanOn (D.W.X n)
      (fun t => (rawLift D.a (D.W.X n) ((D.A hm).v x n) t)^2)) atTop (𝓝 (‖D.raw hm x‖^2)) := by
  have h := (D.A hm).raw_norm_limit hm hx
  have he := D.raw_inc hm ((D.slices hm).reps.pick x)
  rw [(D.slices hm).reps.right x hx] at he
  rw [he,← real_inner_self_eq_norm_sq,D.W.inner_limit _ _ (h.congr (fun n => by simp only [sq]; rfl))]
  exact h

theorem pair_read {x y : (D.slices hm).S.H} (hx : x ∈ (D.A hm).G) (hy : y ∈ (D.A hm).G) :
    Tendsto (fun n => meanOn (D.W.X n)
      (fun t => rawLift D.a (D.W.X n) ((D.A hm).v x n) t * (D.A hm).v y n t))
      atTop (𝓝 ⟪D.raw hm x,D.embed hm y⟫) := by
  have h := raw_mixed_limit hm D.pos D.small D.grows
    ((D.A hm).bounded x hx) ((D.A hm).bounded y hy) ((D.A hm).joint x hx y hy)
  have he := D.raw_inc hm ((D.slices hm).reps.pick x)
  have hf := D.ordinary_inc hm ((D.slices hm).reps.pick y)
  rw [(D.slices hm).reps.right x hx] at he
  rw [(D.slices hm).reps.right y hy] at hf
  rw [he,hf]
  have hp := D.W.inner_limit (D.prime hm ((D.slices hm).reps.pick x))
    (D.plain hm ((D.slices hm).reps.pick y)) (c := -(-⟪(D.A hm).U x,y⟫)) h
  rw [hp]
  exact h

end ScalarData
end
end Liouville
