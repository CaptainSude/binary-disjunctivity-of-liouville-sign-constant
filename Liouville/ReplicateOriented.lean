import Liouville.ReplicateColumns
namespace Liouville.Replicate
open Finset Tower
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}
  {P U : Finset ℕ} {C K r : ℕ}
  {R S Dsp : V × ℕ → V × ℕ → Prop}
  {cover : V × ℕ → Finset (V × ℕ)}

def rev (i : I × Bool) : I × Bool := (i.1,!i.2)

variable [Group G]

def oriented (D : Network V I G) : Network V (I × Bool) G where
  src i := if i.2 then D.dst i.1 else D.src i.1
  dst i := if i.2 then D.src i.1 else D.dst i.1
  p i := if i.2 then D.q i.1 else D.p i.1
  q i := if i.2 then D.p i.1 else D.q i.1
  left i := if i.2 then (D.left i.1)⁻¹ else D.left i.1
  path := D.path
  vertices := D.vertices
  edges := D.edges ×ˢ univ
  inside := by
    rintro ⟨i,b⟩ h
    have h' := D.inside i (mem_product.mp h).1
    cases b
    · exact h'
    exact h'.symm

def both (A : Part D) : Part (oriented D) where
  verts := A.verts
  links := A.links ×ˢ univ
  vsub := A.vsub
  esub _ h := mem_product.mpr ⟨A.esub (mem_product.mp h).1,mem_univ _⟩
  endpoints := by
    rintro ⟨i,b⟩ h
    have h' := A.endpoints i (mem_product.mp h).1
    cases b
    · exact h'
    exact h'.symm

@[simp] theorem mem_both {i : I × Bool} : i ∈ (both A).links ↔ i.1 ∈ A.links := by
  simp [both]

theorem rev_mem (i : I × Bool) (hi : i ∈ (both A).links) : rev i ∈ (both A).links :=
  mem_both.mpr ((mem_both (i:=i)).mp hi)

@[simp] theorem rev_rev (i : I × Bool) : rev (rev i) = i := by
  simp [rev]

end
end Liouville.Replicate
