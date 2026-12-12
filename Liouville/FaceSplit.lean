import Liouville.IntegerMarginal
namespace Liouville.Interval
open Finset
noncomputable section
variable {k L : ℕ}

def pad (f : Fin L → ℝ) (z : ℤ) := if h : 0 ≤ z ∧ z < L then f ⟨z.toNat,by omega⟩ else 0

abbrev Family (k L : ℕ) := Vertex k → Fin L → ℝ

def term (F : Family k L) (x : Fin L) (d : Dir k L) :=
  ∏ A, pad (F A) (point x d A)

def mixed (F : Family k L) := ∑ b : Box k L, ∏ A, F A (atV b A)

theorem term_valid (F : Family k L) (b : Box k L) :
    term F b.val.1 b.val.2 = ∏ A, F A (atV b A) := by
  apply prod_congr rfl
  intro A _
  rw [pad,dif_pos (b.property A)]
  rfl

theorem term_invalid (F : Family k L) (x : Fin L) (d : Dir k L) (h : ¬ Valid x d) :
    term F x d = 0 := by
  obtain ⟨A,ha⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ A) (dif_neg ha)

abbrev Flat (i : Fin k) (L : ℕ) := {d : Dir k L // (d i).val = 0}
abbrev Pair (i : Fin k) (L : ℕ) := Flat i L × Fin L × Fin L

def join (i : Fin k) (p : Pair i L) : Dir k L :=
  Function.update p.1.val i ⟨(p.2.2.val:ℤ)-p.2.1.val,by constructor <;> omega⟩

def splitAt (i : Fin k) (b : Box k L) : Pair i L :=
  (⟨Function.update b.val.2 i ⟨0,by constructor <;> omega⟩,by simp⟩,
    b.val.1,atV b {i})

theorem restore (i : Fin k) (b : Box k L) : join i (splitAt i b) = b.val.2 := by
  funext j
  by_cases h : j = i
  · subst j
    apply Subtype.ext
    simp [join,splitAt,atV_cast,point]
  simp [join,splitAt,h]

theorem split_inj (i : Fin k) : Function.Injective (splitAt (L := L) i) := by
  intro a b h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun p => p.2.1) h) (by
    rw [← restore i a,← restore i b,h])

theorem split_mem (i : Fin k) (p : Pair i L) (h : Valid p.2.1 (join i p)) :
    p ∈ Set.range (splitAt i) := by
  let b : Box k L := ⟨(p.2.1,join i p),h⟩
  refine ⟨b,Prod.ext ?_ (Prod.ext rfl ?_)⟩
  · apply Subtype.ext
    funext j
    by_cases he : j = i
    · subst j
      apply Subtype.ext
      simp [splitAt,p.1.property]
    simp [splitAt,join,b,he]
  apply Fin.ext
  apply Int.ofNat_injective
  change ((atV b {i}).val:ℤ) = _
  rw [atV_cast]
  simp [point,b,join]

theorem mixed_pairs (F : Family k L) (i : Fin k) :
    mixed F = ∑ p : Pair i L, term F p.2.1 (join i p) := by
  apply Fintype.sum_of_injective _ (split_inj i)
  · intro p hp
    exact term_invalid _ _ _ (fun h => hp (split_mem i p h))
  intro b
  rw [restore,← term_valid F b]
  rfl

end
end Liouville.Interval
