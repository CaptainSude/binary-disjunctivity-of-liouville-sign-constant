import Liouville.LatticeSpan
namespace Liouville.Subgrid
noncomputable section
variable {G E : Type} [Group G] [AddCommGroup E] [Module ℝ E] [TopologicalSpace G]
    {k : ℕ} {S : System k G} {P : Layers S} {logCoord : G → E}

structure BaseLayers (P : Layers S) (logCoord : G → E) : Prop where
  faithful : Function.Injective logCoord
  initial : P.group 0 = ⊤
  finite : ∃ d, P.group (d+1) = ⊥
  spans : ∀ i x, x ∈ P.group i → logCoord x ∈ logSpan logCoord S.lattice ⊤ (P.group i)
  clear : ∀ i, ∀ x ∈ P.group i, x ∈ S.lattice → ∀ y ∈ P.group i, y ∈ S.lattice → ∀ a b : ℤ,
    ∃ z ∈ P.group i, z ∈ S.lattice ∧ ∃ c : ℝ, c ≠ 0 ∧
      logCoord z = c • ((a:ℝ) • logCoord x - (b:ℝ) • logCoord y)
  flows : ∀ i x, x ∈ P.group i →
    ∃ e : ℝ → G, Continuous e ∧ e 1 = x ∧ (∀ t u, e (t+u) = e t * e u) ∧
    (∀ t, e t ∈ P.group i ∧ logCoord (e t) = t • logCoord x) ∧
    ∀ K : Set G, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ ∈ S.tests, ∀ a ∈ K, ∀ t u w, |φ (a*(e t*w)) - φ (a*(e u*w))| ≤ C*|t-u|

theorem BaseLayers.rational (h : BaseLayers P logCoord) : RationalLayers P logCoord := by
  refine ⟨h.faithful,h.initial,h.finite,?_,?_⟩
  · intro A ha i x hx hd
    exact ha.span _ (h.spans i) (h.clear i) x hx hd
  intro A ha i x hx hd
  obtain ⟨e,he,h1,hm,hs,hl⟩ := h.flows i x hd
  refine ⟨e,he,h1,hm,fun t => ⟨?_,hs t⟩,hl⟩
  exact ha.linear_mem hx hx t 0 (by simp [(hs t).2])

end
end Liouville.Subgrid
