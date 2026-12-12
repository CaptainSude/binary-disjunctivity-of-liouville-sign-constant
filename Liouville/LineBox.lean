import Liouville.LineSegments
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section

theorem one_product {H : ℕ} (n : Fin (0+1) → Fin H) (v : Row) :
    segmentProduct (fun _ : Vertex 0 => v) n = v (n 0).val := by
  rw [segmentProduct,prod_eq_single ∅]
  · simp [vertexIndex]
  · intro A _ h
    exact False.elim (h (Subsingleton.elim _ _))
  exact fun h => False.elim (h (mem_univ _))

theorem single_box {p : ℕ} (hp : 0 < p) (H a : ℕ) (v : Row) :
    ∃ t : BlockPoint (0+1) p,
      boxError t (segmentProduct (N := H) (fun _ : Vertex 0 => v)) =
      ∑ n ∈ range H, discrepancy p (a+n) * v n := by
  obtain ⟨u,hu⟩ := CellFrame.grid_digit hp (Nat.coprime_one_right p) a (0 : Fin 1)
  refine ⟨fun _ => u,?_⟩
  rw [boxError,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin H))
  intro n
  have h (m : ℕ) : p ∣ a+m ↔ m%p = u.val := by
    rw [← hu]
    simp only [expandCoord,anchor,Fin.val_zero,Nat.cast_one,Int.ediv_one,one_mul]
    norm_cast
    simp
  have he : (∀ i, (n i).val % p = u.val) ↔ p ∣ a+(n 0).val := by
    rw [h]
    exact ⟨fun hh => hh 0,fun hh i => by rw [Subsingleton.elim i 0]; exact hh⟩
  simp only [one_product,he]
  simp only [discrepancy,Nat.zero_add,pow_one]
  rfl

theorem sum_chunks (K H : ℕ) (F : Row) :
    ∑ n ∈ range (K*H), F n = ∑ j ∈ range K, ∑ n ∈ range H, F (j*H+n) := by
  induction K with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

end
end Liouville.Interval
