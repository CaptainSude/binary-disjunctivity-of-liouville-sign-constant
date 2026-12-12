import Liouville.LocalBessel
namespace Liouville.LocalSieve
open Finset
open scoped Classical
variable {ι : Type}
noncomputable section

def linked (R : ι → ι → Prop) (s : Finset ι) :=
  ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ R i j

theorem incoming {s : Finset ι} (hs : s.Nonempty) {R : ι → ι → Prop} {m : ℕ}
    (hm : ∀ x ∈ s, (s.filter (R x)).card ≤ m) :
    ∃ x ∈ s, (s.filter fun y => R y x).card ≤ m := by
  by_contra! h
  have he : ∑ x ∈ s, m < ∑ x ∈ s, (s.filter fun y => R y x).card :=
    sum_lt_sum_of_nonempty hs h
  simp only [card_filter] at he
  rw [sum_comm (s := s) (t := s)] at he
  exact he.not_ge (sum_le_sum fun x hx => by simpa only [card_filter] using hm x hx)

theorem sparse {R : ι → ι → Prop} {m k : ℕ} {s : Finset ι}
    (hm : ∀ x ∈ s, (s.filter (R x)).card ≤ m)
    (hl : ∀ t ⊆ s, t.card = k+1 → linked R t) :
    s.card ≤ k*(2*m+1) := by
  induction k generalizing s with
  | zero =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := hs
      obtain ⟨i,hi,j,hj,hn,_⟩ := hl {x} (singleton_subset_iff.mpr hx) (card_singleton _)
      exact (hn ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
    simp [not_nonempty_iff_eq_empty.mp hs]
  | succ k ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx,hb⟩ := incoming hs hm
      let B := insert x ((s.filter (R x)) ∪ (s.filter fun y => R y x))
      have hB : B.card ≤ 2*m+1 := by
        apply (card_insert_le _ _).trans
        have hc := (card_union_le _ _).trans (Nat.add_le_add (hm x hx) hb)
        omega
      have ht : x ∉ s \ B := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
      have he : (s \ B).card ≤ k*(2*m+1) := by
        apply ih (fun i hi => (card_le_card (filter_subset_filter _ sdiff_subset)).trans
          (hm i (mem_sdiff.mp hi).1))
        intro t hsub hcard
        have hn : x ∉ t := fun h => ht (hsub h)
        have ha (i) (hi : i ∈ t) : ¬ R x i ∧ ¬ R i x := by
          obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hsub hi)
          simp [B,h₁] at h₂
          tauto
        obtain ⟨i,hi,j,hj,hij,hr⟩ := hl (insert x t)
          (insert_subset hx (hsub.trans sdiff_subset)) (by rw [card_insert_of_notMem hn,hcard])
        rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with heq|hj
        · exact (hij heq.symm).elim
        · exact ((ha _ hj).1 hr).elim
        · subst j; exact ((ha _ hi).2 hr).elim
        · exact ⟨i,hi,j,hj,hij,hr⟩
      have hc := card_le_card (show s ⊆ (s \ B) ∪ B by
        intro i hi; by_cases h : i ∈ B <;> simp [hi,h])
      rw [Nat.succ_mul]
      exact hc.trans ((card_union_le _ _).trans (Nat.add_le_add he hB))
    simp [not_nonempty_iff_eq_empty.mp hs]
end
end Liouville.LocalSieve
