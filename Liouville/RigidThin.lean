import Liouville.RigidBridge
namespace Liouville.Tower.Priming
open Finset
noncomputable section
variable {G V I : Type} [Group G] {Γ : Subgroup G} {m z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r : ℕ} {L : ℝ} {D : Network V I G}
  {R : Layer Γ m z} {c : V → ℝ} {Q : Finset ℕ} {bad : V → Finset ℕ}

def Unique (E : Finset I) (v : I → V) (p q : I → ℕ) :=
  ∀ i ∈ E, ∀ j ∈ E, v i = v j → p i = p j → q i = q j → i = j

theorem discard {E : Finset I} {S : Finset V} {v : I → V} {p q : I → ℕ} {K : ℕ}
    (hu : Unique E v p q) (hv : ∀ i ∈ E, v i ∈ S)
    (hp : ∀ i ∈ E, p i ∈ Q) (hb : ∀ x, (bad x).card ≤ K) :
    (E.filter (fun i => q i ∈ bad (v i))).card ≤ S.card * (Q.card*K) := by
  let f : I → Σ _ : V, ℕ × ℕ := fun i => ⟨v i,p i,q i⟩
  let T := S.sigma (fun x => Q ×ˢ bad x)
  have hf : Set.MapsTo f ↑(E.filter (fun i => q i ∈ bad (v i))) ↑T := by
    intro i hi
    obtain ⟨he,hb⟩ := mem_filter.mp hi
    exact mem_sigma.mpr ⟨hv i he,mem_product.mpr ⟨hp i he,hb⟩⟩
  have he : Set.InjOn f ↑(E.filter (fun i => q i ∈ bad (v i))) := by
    intro i hi j hj hij
    refine hu i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ?_ ?_ ?_
    · exact congrArg Sigma.fst hij
    · exact congrArg (fun z => z.snd.1) hij
    · exact congrArg (fun z => z.snd.2) hij
  refine (card_le_card_of_injOn f hf he).trans ?_
  unfold T
  rw [card_sigma]
  apply sum_le_card_nsmul _ _ _
  intro v _
  rw [card_product]
  exact Nat.mul_le_mul_left _ (hb v)

def clean (D : Network V I G) (bad : V → Finset ℕ) : Part D where
  verts := D.vertices
  links := D.edges.filter (fun i => D.q i ∉ bad (D.src i) ∧ D.p i ∉ bad (D.dst i))
  vsub := Subset.rfl
  esub := filter_subset _ _
  endpoints _ hi := D.inside _ (mem_filter.mp hi).1

structure Ordered (D : Network V I G) (Q : Finset ℕ) : Prop where
  first : ∀ i ∈ D.edges, D.p i ∈ Q
  second : ∀ i ∈ D.edges, D.q i ∈ Q
  source : Unique D.edges D.src D.p D.q
  target : Unique D.edges D.dst D.q D.p

omit [Group G] in
theorem clean_cost {K : ℕ} (ho : Ordered D Q) (hb : ∀ v, (bad v).card ≤ K) :
    D.edges.card ≤ (clean D bad).links.card + 2*D.vertices.card*Q.card*K := by
  classical
  let U := D.edges.filter (fun i => D.q i ∈ bad (D.src i))
  let T := D.edges.filter (fun i => D.p i ∈ bad (D.dst i))
  have hu : U.card ≤ D.vertices.card * (Q.card*K) :=
    discard ho.source (fun i hi => (D.inside i hi).1) ho.first hb
  have ht : T.card ≤ D.vertices.card * (Q.card*K) :=
    discard ho.target (fun i hi => (D.inside i hi).2) ho.second hb
  have he : D.edges ⊆ (clean D bad).links ∪ (U ∪ T) := by
    intro i hi
    by_cases hq : D.q i ∈ bad (D.src i)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hq⟩))
    by_cases hp : D.p i ∈ bad (D.dst i)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,hp⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hi,hq,hp⟩)
  refine (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact (card_union_le U T).trans ((Nat.add_le_add hu ht).trans (by ring_nf; exact le_rfl))
end
end Liouville.Tower.Priming
