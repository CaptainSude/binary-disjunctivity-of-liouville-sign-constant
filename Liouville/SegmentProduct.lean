import Liouville.OrbitSegments
namespace Liouville.Interval
open Fit Finset Residues
open scoped Classical
noncomputable section
variable {x T d M H N : ℕ} {a : ℝ}

def vertexIndex (A : Vertex d) (n : Fin (d+1) → Fin N) :=
  (n 0).val + ∑ i ∈ A, (n i.succ).val

def segmentProduct (V : Vertex d → Row) (n : Fin (d+1) → Fin N) :=
  ∏ A, V A (vertexIndex A n)

namespace CellFrame
variable (F : CellFrame d T M)

def intercept (A : Vertex d) :=
  anchor F.start F.r + ∑ i ∈ A, anchor (-(T:ℤ)) (F.h i)

theorem site_affine (n : CellPoint d T M) (A : Vertex d) :
    F.site n A = F.intercept A + M * (vertexIndex A n:ℤ) := by
  unfold site linearTerm base step expandCoord intercept vertexIndex
  rw [sum_add_distrib,← mul_sum,Nat.cast_add,Nat.cast_sum]
  ring

def rows (V : Vertex d → Row) (A : Vertex d) := gate F.start T (F.intercept A) M (V A)

theorem mask_eq (V : Vertex d → Row) :
    F.mask V = segmentProduct (N := cellSide T M) (F.rows V) := by
  funext n
  unfold mask segmentProduct
  split
  · next h =>
    apply prod_congr rfl
    intro A _
    rw [rows,gate,← F.site_affine n A,if_pos (h A)]
  next h =>
    unfold inside at h
    rw [eq_comm]
    obtain ⟨A,ha⟩ := not_forall.mp h
    apply prod_eq_zero (mem_univ A)
    rw [rows,gate,← F.site_affine n A,if_neg ha]

end CellFrame

variable (s : Finset (Band a x)) (f : Assignment s d)
  {g w : Row} {O P : OrbitClass} {z : ℚ} {K : ℝ}

theorem vertex_segments (hg : O.onTiles H g) (hw : P.onTiles T w)
    (hh : 0 < H) (ht : 0 < T) (hs : ∀ i : s, T ≤ prime s i*H)
    (hz : |(z:ℝ)| ≤ K) (hb : |(bandMass a x)⁻¹| ≤ K)
    (F : CellFrame d T (modulus s f)) (A : Vertex d) :
    segments O K (F.rows (vertexRows s f g w z) A) ∨
    segments P K (F.rows (vertexRows s f g w z) A) := by
  unfold CellFrame.rows vertexRows
  cases h : f (vertexEquiv d A) with
  | none =>
    right
    have h' := gate_segments (T := T) hw ht (show |-(z:ℝ)| ≤ K by rwa [abs_neg]) F.start
      (F.intercept A) (modulus_pos s f) one_pos (one_dvd _) (by simp)
    simpa only [liftDiv,one_dvd,if_true,Nat.div_one,atomValue] using h'
  | some i =>
    left
    have hi : prime s i ∈ primesOf s f := mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,mem_image.mpr ⟨_,mem_univ _,h⟩⟩,rfl⟩
    exact gate_segments hg hh (show |-(bandMass a x)⁻¹| ≤ K by rwa [abs_neg]) F.start
      (F.intercept A) (modulus_pos s f) (prime_pos s i)
      (dvd_prod_of_mem (fun q => q) hi) (hs i)

theorem grid_coprime {v : Finset (Band a x)} (hd : Disjoint s v) (l : v) :
    Nat.Coprime (prime v l) (modulus s f) := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨i,rfl,_⟩ := assigned s f q hq
  apply (Nat.coprime_primes (logBand_mem.mp i.val.property).1 (logBand_mem.mp l.val.property).1).mpr
  intro he
  exact Finset.disjoint_left.mp hd i.property ((Subtype.ext he : i.val = l.val).symm ▸ l.property)

end
end Liouville.Interval
