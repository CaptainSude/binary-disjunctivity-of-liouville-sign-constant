import Liouville.CoeffCoreRegion
import Liouville.CoeffExactOrient
namespace Liouville.Coeff
open Finset Tower Replicate
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}
variable [Group G]

theorem both_distinct (ho : Ordered A) :
    ∀ i ∈ (both A).links, (oriented D).p i ≠ (oriented D).q i := by
  rintro ⟨i,c⟩ hi
  have hm := (ho i (mem_both.mp hi)).ne
  cases c
  · exact hm
  exact hm.symm
end
end Liouville.Coeff
