import Liouville.LocalClique
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

def Clique (R : α → α → Prop) (F : Finset α) := ∀ x ∈ F, ∀ y ∈ F, R x y

def Closure (k : ℕ) (R S : α → α → Prop) :=
  ∀ x y, ∀ F : Finset α, k ≤ F.card → (∀ z ∈ F, R x z ∧ R z y) → S x y

def Sparse (k : ℕ) (P : Finset (Finset α)) :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card < k

def Dominates (k : ℕ) (C P : Finset (Finset α)) :=
  ∀ A ∈ C, ∃ B ∈ P, A.card ≤ B.card ∧ k ≤ (A ∩ B).card

theorem greedy (C : Finset (Finset α)) (h : ∀ F ∈ C, k ≤ F.card) :
    ∃ P ⊆ C, Sparse k P ∧ Dominates k C P := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hn : C.Nonempty
    · obtain ⟨F,hf,hm⟩ := C.exists_max_image Finset.card hn
      let D := C.filter fun A => (A ∩ F).card < k
      have hd : D ⊆ C := filter_subset _ _
      have he : F ∉ D := by simp [D,not_lt,h F hf]
      obtain ⟨P,hp,hs,ht⟩ := ih D ((ssubset_iff_of_subset hd).mpr ⟨F,hf,he⟩)
        (fun A ha => h A (hd ha))
      refine ⟨insert F P,insert_subset hf (hp.trans hd),?_,?_⟩
      · intro A hA B hB hne
        rcases mem_insert.mp hA with rfl|ha <;> rcases mem_insert.mp hB with rfl|hb
        · contradiction
        · rw [inter_comm]
          exact (mem_filter.mp (hp hb)).2
        · exact (mem_filter.mp (hp ha)).2
        exact hs A ha B hb hne
      intro A ha
      rcases le_or_gt k (A ∩ F).card with h₁|h₁
      · exact ⟨F,mem_insert_self _ _,hm A ha,h₁⟩
      obtain ⟨B,hb,hs,he⟩ := ht A (mem_filter.mpr ⟨ha,h₁⟩)
      exact ⟨B,mem_insert_of_mem hb,hs,he⟩
    exact ⟨∅,empty_subset _,by simp [Sparse],by simp [Dominates,not_nonempty_iff_eq_empty.mp hn]⟩

def shell (C : Finset (Finset α)) (k : ℕ) (F : Finset α) :=
  (C.filter fun A => k ≤ (A ∩ F).card).biUnion id

theorem inside {A F : Finset α} (ha : A ∈ C) (hb : k ≤ (A ∩ F).card) :
    A ⊆ shell C k F :=
  fun _ hx => mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨ha,hb⟩,hx⟩

theorem reflexive {F : Finset α} (hf : F ∈ C) (hb : k ≤ F.card) :
    F ⊆ shell C k F := inside hf (by simpa using hb)

theorem enlarge (hc : ∀ A ∈ C, Clique R A) (h₁ : Closure k R S) (h₂ : Closure l S T)
    {F : Finset α} (hf : F ∈ C) (hl : l ≤ F.card) : Clique T (shell C k F) := by
  intro x hx y hy
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨B,hb,hy⟩ := mem_biUnion.mp hy
  obtain ⟨ha,hxa⟩ := mem_filter.mp ha
  obtain ⟨hb,hyb⟩ := mem_filter.mp hb
  apply h₂ x y F hl
  intro z hz
  constructor
  · apply h₁ x z _ hxa
    intro a h
    exact ⟨hc A ha x hx a (mem_inter.mp h).1,hc F hf a (mem_inter.mp h).2 z hz⟩
  apply h₁ z y _ hyb
  intro a h
  exact ⟨hc F hf z hz a (mem_inter.mp h).2,hc B hb a (mem_inter.mp h).1 y hy⟩

end
end Liouville.ClusterPack
