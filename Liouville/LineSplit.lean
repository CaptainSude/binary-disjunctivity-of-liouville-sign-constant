import Liouville.LineBox
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x W r H p : ℕ}

def chunks (W r H : ℕ) := (W/r+1)/H+1

theorem chunks_cover (j : Index x W) (hr : 0 < r) (hh : 0 < H) :
    size j r ≤ chunks W r H * H := by
  apply (size_le j hr (Nat.lt_mul_div_succ W hr).le).trans
  rw [chunks,mul_comm]
  exact (Nat.lt_mul_div_succ _ hh).le

theorem chunks_cost (hh : 0 < H) (hw : r*H ≤ W) :
    chunks W r H * H * r ≤ 3*W := by
  rw [chunks,Nat.succ_mul,add_mul]
  have h := Nat.mul_le_mul_right r (Nat.div_mul_le_self (W/r+1) H)
  rw [Nat.succ_mul] at h
  have hl := Nat.div_mul_le_self W r
  have hu := Nat.le_mul_of_pos_right r hh
  rw [mul_comm H r]
  omega

abbrev LineIndex (x W r H : ℕ) := Index x W × Fin (chunks W r H)

def linePiece (f g : Row) (b : LineIndex x W r H) (_ : Vertex 0) :=
  chunkRow b.1 r (b.2.val*H) H f g

theorem split_line (hr : 0 < r) (hh : 0 < H) (hp : 0 < p)
    (f g : Row) (j : Index x W) :
    ∃ t : Fin (chunks W r H) → BlockPoint (0+1) p,
      (∑ n ∈ range (size j r), discrepancy p (offset j r+n+1) * lineRow j r f g n) =
      ∑ k, boxError (t k) (segmentProduct (N := H)
        (linePiece f g (r := r) (H := H) (j,k))) := by
  let L := size j r
  let F := fun n => if n < L then discrepancy p (offset j r+n+1)*lineRow j r f g n else 0
  choose t ht using fun k : Fin (chunks W r H) => single_box hp H
    (offset j r+k.val*H+1) (chunkRow j r (k.val*H) H f g)
  refine ⟨t,?_⟩
  have he : (∑ n ∈ range L, discrepancy p (offset j r+n+1)*lineRow j r f g n) =
      ∑ n ∈ range (chunks W r H * H), F n := by
    rw [← sum_subset (range_mono (chunks_cover j hr hh))
      (f := F) (fun n _ hn => if_neg (mt mem_range.mpr hn))]
    exact sum_congr rfl fun n hn => (if_pos (mem_range.mp hn)).symm
  rw [he,sum_chunks,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [show linePiece f g (r := r) (H := H) (j,k) =
    (fun _ : Vertex 0 => chunkRow j r (k.val*H) H f g) from rfl,ht]
  apply sum_congr rfl
  intro n hn
  simp only [F,chunkRow,L,mem_range.mp hn,true_and,mul_ite,mul_zero]
  rw [show offset j r+k.val*H+1+n = offset j r+(k.val*H+n)+1 by omega]

end
end Liouville.Interval
