import Liouville.OrbitBridge

namespace Liouville
noncomputable section

structure Rule (R E : Type) where
  run : R → (ℕ → E) → E
  width : R → ℕ
  finite : ∀ q f g, (∀ i < width q, f i = g i) → run q f = run q g

namespace Rule
variable {R E : Type} (F : Rule R E) (seed : E)

def extend {n : ℕ} (f : Fin n → E) (i : ℕ) := if h : i < n then f ⟨i,h⟩ else seed

def stage : ℕ → Set E
  | 0 => {seed}
  | n+1 => stage n ∪ ⋃ q : R, Set.range (fun f : Fin (F.width q) → stage n =>
      F.run q (extend seed (Subtype.val ∘ f)))

theorem mono : Monotone (F.stage seed) := by
  apply monotone_nat_of_le_succ
  intro n
  change F.stage seed n ⊆ F.stage seed (n+1)
  rw [stage]
  exact Set.subset_union_left

def pool := ⋃ n, F.stage seed n

theorem contains : seed ∈ F.pool seed := Set.mem_iUnion.mpr ⟨0,by simp [stage]⟩

theorem countable [Countable R] : (F.pool seed).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    letI := ih.to_subtype
    rw [stage]
    exact ih.union (Set.countable_iUnion fun _ => Set.countable_range _)

theorem valid (ok : E → Prop) (hs : ok seed) (hr : ∀ q f, ok (F.run q f)) :
    ∀ x ∈ F.pool seed, ok x := by
  intro x h
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
  induction n with
  | zero => simpa [show x = seed from hn] using hs
  | succ n ih =>
    rw [stage] at hn
    rcases hn with h|h
    · exact ih h
    obtain ⟨q,f,rfl⟩ := Set.mem_iUnion.mp h
    exact hr _ _

theorem closed (q : R) (f : ℕ → E) (h : ∀ i, f i ∈ F.pool seed) :
    F.run q f ∈ F.pool seed := by
  choose n hn using fun i => Set.mem_iUnion.mp (h i)
  let N := (Finset.range (F.width q)).sup n
  let g : Fin (F.width q) → F.stage seed N := fun i =>
    ⟨_,F.mono seed (show n i ≤ N from Finset.le_sup (f := n) (Finset.mem_range.mpr i.isLt)) (hn i)⟩
  refine Set.mem_iUnion.mpr ⟨N+1,?_⟩
  rw [stage]
  refine Or.inr (Set.mem_iUnion.mpr ⟨q,g,F.finite q _ _ ?_⟩)
  intro i hi
  simp [extend,hi,g]

end Rule
end
end Liouville
