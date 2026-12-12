import Liouville.CoeffExactScale

namespace Liouville.Coeff
open Tower Replicate
noncomputable section
variable {G I V : Type} [Group G] {D : Network V I G} {A : Part D}
  {m j : ℕ} {a : V → ℝ} {ε : ℝ}

/-- The scaling used to eliminate the initial denominator is compatible
with traversal in either direction in the pruned graph. -/
theorem both_steps
    (h : ∀ i ∈ A.links, Near m ε ((D.q i:ℝ)^j*a (D.src i) - (D.p i:ℝ)^j*a (D.dst i))) :
    ∀ i ∈ (both A).links, Step j (m*ε)
      (m*a ((oriented D).src i)) (m*a ((oriented D).dst i))
      ((oriented D).p i) ((oriented D).q i) := by
  rintro ⟨i,b⟩ hi
  have hi' := h i (mem_both.mp hi)
  cases b
  · exact hi'.step
  exact hi'.reverse

theorem both_near
    (h : ∀ i ∈ A.links, Near m ε ((D.q i:ℝ)^j*a (D.src i) - (D.p i:ℝ)^j*a (D.dst i))) :
    ∀ i ∈ (both A).links, Near 1 (m*ε)
      (((oriented D).q i:ℝ)^j*(m*a ((oriented D).src i)) -
        ((oriented D).p i:ℝ)^j*(m*a ((oriented D).dst i))) :=
  fun i hi => near_one.mpr (both_steps (A:=A) h i hi)

end
end Liouville.Coeff
