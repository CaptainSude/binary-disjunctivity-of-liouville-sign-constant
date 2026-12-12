import Liouville.Pool
namespace Liouville.OrbitPredictor
open Filter Windows Residues
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}

abbrev Entry := ℕ × Rows

def Library.entries (L : P.Library hx S) (i : ℕ) : Entry :=
  (L.depth i,(L.atoms.basis hx).g i)

theorem closed_library {R : Type} [Countable R] (F : Rule R Entry)
    (hr : ∀ q f, Generated.Bounded (F.run q f).2 1 ∧ LocalRows P.a (X ∘ S.φ) (F.run q f).2) :
    ∃ L : P.Library hx S, (∀ j, L.entries j = (0,P.g ∘ S.φ) ∨
      ∃ q f, L.entries j = F.run q f) ∧ ∀ q, ∃ i, L.entries (i+1) = F.run q L.entries := by
  let seed : Entry := (0,P.g ∘ S.φ)
  let ok : Entry → Prop := fun e => Generated.Bounded e.2 1 ∧ LocalRows P.a (X ∘ S.φ) e.2
  have hs : ok seed := by
    obtain ⟨O,h⟩ := P.rows
    exact ⟨fun n => P.bound (S.φ n),O,S.mono.tendsto_atTop.eventually h⟩
  letI := (F.countable seed).to_subtype
  letI : Nonempty (F.pool seed) := ⟨seed,F.contains seed⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (F.pool seed)
  have hv (i) := F.valid seed ok hs hr _ (e i).property
  let L : P.Library hx S := ⟨fun i => (e i).val.2,fun i => (hv i).1,fun i => (hv i).2,
    fun i => Nat.casesOn i 0 (fun j => (e j).val.1)⟩
  have hp : ∀ i, L.entries i ∈ F.pool seed := by
    rintro (_|i)
    · exact F.contains seed
    · exact (e i).property
  have hor := F.valid seed (fun x => x = seed ∨ ∃ q f, x = F.run q f)
    (.inl rfl) (fun q f => .inr ⟨q,f,rfl⟩)
  refine ⟨L,fun j => hor _ (hp j),fun q => ?_⟩
  obtain ⟨i,hi⟩ := he ⟨_,F.closed seed q L.entries hp⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end
end Liouville.OrbitPredictor
