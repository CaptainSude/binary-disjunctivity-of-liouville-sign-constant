import Liouville.MertensBridge
namespace Liouville.Explicit
open Finset Filter Topology Spectrum
noncomputable section

theorem abel {s : Finset ℕ} {u : ℕ → ℂ} {w : ℕ → ℝ} {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hw : ∀ p ∈ s, 0 ≤ w p ∧ w p ≤ A)
    (hm : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → w q ≤ w p)
    (ht : ‖∑ p ∈ s, u p‖ ≤ B)
    (hp : ∀ q ∈ s, ‖∑ p ∈ s with p < q, u p‖ ≤ B) :
    ‖∑ p ∈ s, w p • u p‖ ≤ A*B := by
  induction s using Finset.strongInductionOn generalizing w A with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let m := s.max' hs
      have h := s.max'_mem hs
      have he : s.erase m = s.filter (· < m) := by
        ext p
        exact ⟨fun hx => mem_filter.mpr ⟨mem_of_mem_erase hx,s.lt_max'_of_mem_erase_max' hs hx⟩,
          fun hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.ne,(mem_filter.mp hx).1⟩⟩
      have hh := ih (s.erase m) (erase_ssubset h) (w := fun p => w p - w m)
        (sub_nonneg.mpr (hw m h).2)
        (fun p hx => ⟨sub_nonneg.mpr (hm p (mem_of_mem_erase hx) m h (s.le_max' _ (mem_of_mem_erase hx))),
          sub_le_sub (hw p (mem_of_mem_erase hx)).2 le_rfl⟩)
        (fun p hx q hy hl => sub_le_sub (hm p (mem_of_mem_erase hx) q (mem_of_mem_erase hy) hl) le_rfl)
        (by rw [he]; exact hp m h) (by
          intro q hq
          have hq' := s.lt_max'_of_mem_erase_max' hs hq
          rw [he,filter_filter]
          rw [show s.filter (fun p => p < m ∧ p < q) = s.filter (· < q) by
            ext p; simp only [mem_filter,and_congr_right_iff]; intro _; exact ⟨And.right,fun ht => ⟨ht.trans hq',ht⟩⟩]
          exact hp q (mem_of_mem_erase hq))
      have eq : ∑ p ∈ s, w p • u p =
          (∑ p ∈ s.erase m, (w p - w m) • u p) + w m • ∑ p ∈ s, u p := by
        rw [sum_erase_eq_sub (h := h)]
        simp [sub_smul,sum_sub_distrib,smul_sum,m]
      rw [eq]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw m h).1]
      linarith only [hh,mul_le_mul_of_nonneg_left ht (hw m h).1]
    simp [not_nonempty_iff_eq_empty.mp hs,mul_nonneg ha hb]

end
end Liouville.Explicit
