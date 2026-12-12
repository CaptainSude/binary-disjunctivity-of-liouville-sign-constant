import Liouville.FixedBand
import Liouville.RowTest
namespace Liouville.ScalarData
open Filter Windows Topology Residues Finset
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℝ V] (D : ScalarData V) (hm : MertensInput)
  {K : ℕ} (hk : 0 < K) {x : V} (hx : x ∈ D.B)

def batch (i : Fin K) (x : V) (n : ℕ) :=
  groupLift (bin (colours D.a hk (D.W.X n)) i) (D.v x n)

include hm hx in
theorem batch_mem (i : Fin K) : D.batch hk i x ∈ D.W.rows := by
  let E : ScalarData V := {D with seed := x, member := hx}
  let y := (E.slices hm).S.inc x
  have hy : y ∈ (E.A hm).G := ⟨x,hx,rfl⟩
  have he : (E.A hm).v y = D.v x :=
    (E.slices hm).seed_read ((E.slices hm).operators hm) hm
  have h := E.portion_mem hm hy (fun n => colours D.a hk (D.W.X n))
    (colours_limit hm D.pos D.grows hk) i
  rw [he] at h
  exact h

def groupRow (hm : MertensInput) (hk : 0 < K) {x : V} (hx : x ∈ D.B) (i : Fin K) :
    D.W.rows := ⟨_,D.batch_mem hm hk hx i⟩

include hm hx in
theorem batch_sum :
    D.raw hm ((D.slices hm).S.inc x) = ∑ i, D.W.space.inc (D.groupRow hm hk hx i) := by
  rw [D.raw_inc,← map_sum]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_sum]
  funext n t
  rw [Finset.sum_apply,Finset.sum_apply]
  exact (sum_group_lift (colours D.a hk (D.W.X n)) (D.v x n) t).symm

def FixedTests {x : V} (hx : x ∈ D.B) (U : Submodule ℝ (D.slices hm).S.H) : Prop :=
  ∀ K : ℕ, ∀ hk : 0 < K, ∀ i j : Fin K, i ≠ j → ∀ y ∈ U,
    (∀ z ∈ U, ⟪D.W.space.inc (D.groupRow hm hk hx i)-D.embed hm y,D.embed hm z⟫ = 0) →
    D.W.RowTest (D.groupRow hm hk hx i) (D.embed hm y) (D.groupRow hm hk hx j)

theorem fixed_projected {U : Submodule ℝ (D.slices hm).S.H} (h : D.FixedTests hm hx U) :
    (D.A hm).ProjectedGroups ((D.slices hm).S.inc x)
      (D.raw hm ((D.slices hm).S.inc x)) U (D.embed hm) := by
  refine ⟨D.v x,D.bounded x hx,(D.slices hm).norm x,fun K hk => ?_⟩
  obtain ⟨φ,hφ,he⟩ := D.W.sequence (D.groupRow hm hk hx)
  refine ⟨fun n => colours D.a hk (D.W.X n),colours_limit hm D.pos D.grows hk,
    φ,fun i => D.W.space.inc (D.groupRow hm hk hx i),hφ,D.batch_sum hm hk hx,he,?_⟩
  exact fun i j hij y hy ho => D.W.lift (h K hk i j hij y hy ho)

end
end Liouville.ScalarData
