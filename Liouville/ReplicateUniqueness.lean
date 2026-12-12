import Liouville.ReplicateOriented
namespace Liouville.Replicate
open Finset Tower
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}
  {P U : Finset ℕ} {C K r : ℕ}
  {R S Dsp : V × ℕ → V × ℕ → Prop}
  {cover : V × ℕ → Finset (V × ℕ)}

def SrcUnique (A : Part D) :=
  ∀ i ∈ A.links, ∀ j ∈ A.links, D.src i = D.src j → parallel D i j → i = j

def Ordered (A : Part D) := ∀ i ∈ A.links, D.p i < D.q i

variable [Group G]

theorem same_tag (ho : Ordered A) {i j : I × Bool}
    (hi : i ∈ (both A).links) (hj : j ∈ (both A).links)
    (he : parallel (oriented D) i j) : i.2 = j.2 := by
  have hx := ho i.1 (mem_both.mp hi)
  have hy := ho j.1 (mem_both.mp hj)
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  cases b <;> cases c <;> simp [oriented,parallel] at he hx hy ⊢ <;> omega

theorem unique_both (ho : Ordered A) (hu : Unique A) (hs : SrcUnique A) :
    Unique (both A) := by
  rintro ⟨i,b⟩ hi ⟨j,c⟩ hj hd he
  have eq : b = c := same_tag ho hi hj he
  subst c
  refine Prod.ext ?_ rfl
  cases b
  · exact hu i (mem_both.mp hi) j (mem_both.mp hj) hd he
  exact hs i (mem_both.mp hi) j (mem_both.mp hj) hd he.symm

theorem both_primes (hp : ∀ i ∈ A.links, D.p i ∈ P ∧ D.q i ∈ P) :
    ∀ i ∈ (both A).links, (oriented D).p i ∈ P ∧ (oriented D).q i ∈ P := by
  rintro ⟨i,b⟩ hi
  have h := hp i (mem_both.mp hi)
  cases b
  · exact h
  exact h.symm

theorem forward_image (ho : Ordered A) {i : I} (hi : i ∈ A.links) {z : V × ℕ}
    (hz : z ∈ images (both A) P cover r (i,false)) :
    ∃ j ∈ A.links, parallel D i j ∧ D.dst j = z.1 ∧ (D.src j,z.2) ∈ cover (D.src i,r) := by
  obtain ⟨_,⟨j,c⟩,hj,he,hd,hs⟩ := mem_filter.mp hz
  have eq : false = c := same_tag ho (mem_both.mpr hi) hj he
  subst c
  exact ⟨j,mem_both.mp hj,he,hd,hs⟩

theorem backward_image (ho : Ordered A) {i : I} (hi : i ∈ A.links) {z : V × ℕ}
    (hz : z ∈ images (both A) P cover r (i,true)) :
    ∃ j ∈ A.links, parallel D i j ∧ D.src j = z.1 ∧ (D.dst j,z.2) ∈ cover (D.dst i,r) := by
  obtain ⟨_,⟨j,c⟩,hj,he,hd,hs⟩ := mem_filter.mp hz
  have eq : true = c := same_tag ho (mem_both.mpr hi) hj he
  subst c
  exact ⟨j,mem_both.mp hj,he.symm,hd,hs⟩

end
end Liouville.Replicate
