import Liouville.ColorEdges
namespace Liouville.Collision
open Finset
noncomputable section

structure Cells where
  ids : Finset ℕ
  left : ℕ → ℝ
  right : ℕ → ℝ
  positive : ∀ i ∈ ids, left i < right i
  ordered : ∀ i ∈ ids, ∀ j ∈ ids, i < j → right i ≤ left j

namespace Cells
variable (C : Cells)

def width (i : ℕ) := C.right i - C.left i

theorem capacity {S : Finset ℕ} (hs : S ⊆ C.ids) {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ i ∈ S, a ≤ C.left i) (hb : ∀ i ∈ S, C.right i ≤ b) :
    ∑ i ∈ S, C.width i ≤ b-a := by
  induction S using Finset.induction_on_max generalizing b with
  | h0 => simpa using hab
  | step i S hi ih =>
    have h : S ⊆ insert i S := subset_insert _ _
    have hp := mem_insert_self i S
    have ht := ih (h.trans hs) (ha i hp) (fun j hj => ha j (h hj))
      (fun j hj => C.ordered j (hs (h hj)) i (hs hp) (hi j hj))
    rw [sum_insert (fun hx => (hi i hx).false)]
    unfold width at *
    linarith only [ht,hb i hp]

def Samples (F : ℝ → Prop) (r : ℝ) (n : ℕ) :=
  ∃ T : Finset ℝ, T.card = n ∧ (∀ t ∈ T, F t) ∧
    ∀ t ∈ T, ∀ u ∈ T, t ≠ u → r ≤ |t-u|

theorem pack {r : ℝ} (hr : 0 < r) {F : ℝ → Prop} (n : ℕ)
    {S : Finset ℕ} (hs : S ⊆ C.ids)
    (hw : ∀ i ∈ S, C.width i ≤ r) (hf : ∀ i ∈ S, F (C.left i))
    (ht : 2*r*n < ∑ i ∈ S, C.width i) : Samples F r n := by
  induction n generalizing S F with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    have hn : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at ht
      exact (not_lt.mpr (by positivity)) ht
    obtain ⟨i,hi,hm⟩ := S.exists_min_image C.left hn
    let p := fun j => C.left j < C.left i + r
    have hb : ∑ j ∈ S.filter p, C.width j ≤ (C.left i + 2*r)-C.left i := by
      apply C.capacity ((filter_subset _ _).trans hs) (by linarith)
        (fun j hj => hm j (mem_filter.mp hj).1)
      intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      unfold p at hp
      have := hw j hj
      unfold width at this
      linarith
    have hu : 2*r*n < ∑ j ∈ S.filter (fun j => ¬ p j), C.width j := by
      rw [Nat.cast_succ] at ht
      linarith only [ht,hb,sum_filter_add_sum_filter_not S p C.width]
    obtain ⟨T,hc,hf',hd⟩ := ih ((filter_subset _ _).trans hs)
      (fun j hj => hw j (mem_filter.mp hj).1) (F := fun t => F t ∧ C.left i + r ≤ t)
      (fun j hj => ⟨hf j (mem_filter.mp hj).1,le_of_not_gt (mem_filter.mp hj).2⟩) hu
    have hi' : C.left i ∉ T := fun h => by linarith [(hf' _ h).2]
    refine ⟨insert (C.left i) T, by rw [card_insert_of_notMem hi',hc],?_,?_⟩
    · intro t h
      rcases mem_insert.mp h with rfl|h
      · exact hf i hi
      exact (hf' t h).1
    intro t h u g hne
    rcases mem_insert.mp h with rfl|h <;> rcases mem_insert.mp g with rfl|g
    · exact (hne rfl).elim
    · exact le_trans (by linarith [(hf' u g).2]) (neg_le_abs _)
    · exact le_trans (by linarith [(hf' t h).2]) (le_abs_self _)
    exact hd t h u g hne

end Cells
end
end Liouville.Collision
