import Liouville.ShiftMeasure
namespace Liouville.Collision
open Finset MeasureTheory
noncomputable section

def SimpleSet (Y : ℝ) (D : ℕ) (U : Set ℝ) :=
  U ⊆ Set.Icc (-10*Y) (10*Y) ∧
    ∃ (I : Finset Pair) (a b : Pair → ℝ), (I.card:ℝ) ≤ Y^D ∧
      U = ⋃ i ∈ I, Set.Icc (a i) (b i)

namespace Graph
variable {A : Mesh} (G : Graph A)

theorem atPos_bounds {x : ℕ} (hx : x ∈ A.S) : 0 ≤ G.atPos x ∧ G.atPos x ≤ A.Y := by
  obtain ⟨hl,hu⟩ := G.loc _ hx
  have hy := A.positive
  have ha := (le_div_iff₀ hy).mpr (show 1*A.Y ≤ G.pos x by simpa)
  have hb := (div_le_iff₀ hy).mpr hu
  have ht := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one ha)
  exact ⟨mul_nonneg hy.le (Real.log_nonneg ha),
    mul_le_of_le_one_right hy.le (by linarith)⟩

def Fine (A : Mesh) (B : ℕ) :=
  ∀ v, ∀ x ∈ A.S, ∀ i ∈ A.pieces v x, 1/A.Y^B ≤ (A.cells x).width i

theorem pieces_count {B : ℕ} (h : Fine A B) (v : Fin A.V) {x : ℕ} (hx : x ∈ A.S) :
    ((A.pieces v x).card:ℝ) ≤ A.Y^B := by
  have hy := A.positive
  have hu := (single_le_sum (fun w _ => A.nonneg w x hx) (mem_univ v)).trans (A.disjoint x hx)
  rw [A.length v x hx] at hu
  have hl := (sum_le_sum (h v x hx)).trans hu
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at hl
  exact hl

theorem simple_paint {B : ℕ} (hf : Fine A B) (hy : 1 ≤ A.Y) (hm : A.mesh ≤ 1)
    (v : Fin A.V) : SimpleSet A.Y (B+1) (G.paint v) := by
  constructor
  · intro t ht
    obtain ⟨x,hx,hi⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp hi
    have hl := abs_le.mp (A.localize v x hx i hi)
    have hw := A.fine v x hx i hi
    unfold Cells.width at hw
    have hd := G.atPos_bounds hx
    obtain ⟨ha,hb⟩ := hu
    constructor <;> linarith
  let I := fun x => (A.pieces v x).image (fun i => (x,i))
  refine ⟨A.S.biUnion I,fun e => G.atPos e.1+(A.cells e.1).left e.2,
    fun e => G.atPos e.1+(A.cells e.1).right e.2,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_biUnion_le : (A.S.biUnion I).card ≤ _)).trans
    rw [Nat.cast_sum]
    have hh : ∀ x ∈ A.S, ((I x).card:ℝ) ≤ A.Y^B :=
      fun x hx => (Nat.cast_le.mpr card_image_le).trans (pieces_count hf v hx)
    apply (sum_le_sum hh).trans
    rw [sum_const,nsmul_eq_mul,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left A.size (pow_nonneg A.positive.le _)
  ext t
  constructor
  · intro ht
    obtain ⟨x,hx,hi⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp hi
    exact Set.mem_iUnion₂.mpr ⟨(x,i),mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨i,hi,rfl⟩⟩,hu⟩
  intro ht
  obtain ⟨e,he,ht⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨x,hx,hi⟩ := mem_biUnion.mp he
  obtain ⟨i,hmem,rfl⟩ := mem_image.mp hi
  exact Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion₂.mpr ⟨i,hmem,ht⟩⟩

end Graph
end
end Liouville.Collision
