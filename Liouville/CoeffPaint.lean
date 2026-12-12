import Liouville.CoeffMixer
import Liouville.TowerPaint

namespace Liouville.Coeff
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
    {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I} {ψ : ℕ → ℕ}
    {U : ℕ → Mesh} {δ : ℝ}

/-- A realization of all retained edges on a subsequence. Only the
vertices incident to these edges need to have distinct labels. -/
def Paint (A : M.Sequence I) (E : ℕ → Finset I) (ψ : ℕ → ℕ) (U : ℕ → Mesh) :=
  Tendsto (fun i => (U i).Y) atTop atTop ∧ Tendsto (fun i => (U i).mesh) atTop (𝓝 0) ∧
  ∃ B b D C : ℕ, 0 < D ∧ ∀ᶠ i in atTop,
    (U i).Y ≤ A.Y (ψ i) ∧ Graph.Fine (U i) B ∧ Graph.Active (U i) ∧
    CompatibleColors (U i) b D C ∧
    ∃ H : Graph (U i), H.Colored ∧ H.band = A.Q (ψ i) ∧ H.P = A.p (ψ i) ∧
      (∃ label : ℝ → ℕ, Set.InjOn label (↑(ends A E (ψ i))) ∧
        ∀ e ∈ E (ψ i), (label ((A.D (ψ i)).src e),label ((A.D (ψ i)).dst e)) ∈
          H.edges ((A.D (ψ i)).p e,(A.D (ψ i)).q e)) ∧
      ∀ v ∈ (U i).pairs, (U i).overlap v = H.avg v

theorem Paint.count {i : ℕ} {u : Mesh} {H : Graph u}
    (hs : E i ⊆ (A.D i).edges) (hq : H.band = A.Q i)
    (label : ℝ → ℕ) (hf : Set.InjOn label (↑(ends A E i)))
    (he : ∀ e ∈ E i, (label ((A.D i).src e),label ((A.D i).dst e)) ∈
      H.edges ((A.D i).p e,(A.D i).q e)) :
    ((E i).card:ℝ) ≤ H.totalEdges := by
  let D := A.D i
  have hc : (E i).card ≤ ((H.band ×ˢ H.band).sigma H.edges).card := by
    apply card_le_card_of_injOn (fun e => ⟨(D.p e,D.q e),(label (D.src e),label (D.dst e))⟩)
    · intro e h
      refine mem_sigma.mpr ⟨?_,he e h⟩
      rw [hq]
      exact mem_product.mpr ((A.sites i).labels e (hs h))
    intro e h f h' heq
    have hp := Prod.mk.inj (congrArg Sigma.fst heq)
    have hx := Prod.mk.inj (congrArg (fun v : (Σ _ : ℕ × ℕ, ℕ × ℕ) => v.2) heq)
    have h₁ (t) (ht : t ∈ E i) : D.src t ∈ ends A E i :=
      mem_union.mpr (Or.inl (mem_image_of_mem _ ht))
    have h₂ (t) (ht : t ∈ E i) : D.dst t ∈ ends A E i :=
      mem_union.mpr (Or.inr (mem_image_of_mem _ ht))
    exact (A.sites i).distinct e (hs h) f (hs h')
      (hf (h₁ e h) (h₁ f h') hx.1) (hf (h₂ e h) (h₂ f h') hx.2) hp.1 hp.2
  rw [card_sigma] at hc
  unfold Graph.totalEdges
  exact_mod_cast hc

theorem Paint.massive (h : Paint A E ψ U) (hm : Many A E δ) (ht : Tendsto ψ atTop atTop) :
    Graph.Massive U := by
  obtain ⟨hy,hmsh,B,b,D,C,hD,hp⟩ := h
  refine ⟨hy,hmsh,B,b,D,C,δ,fun i => A.p (ψ i),fun i => A.Q (ψ i),hD,hm.1,?_,?_⟩
  · refine ⟨A.bands.1.comp ht,?_,ht.eventually A.bands.2.2⟩
    intro s
    filter_upwards [hy.eventually (eventually_ge_atTop 1),hp,
      ht.eventually (A.bands.2.1 s)] with i h₁ h₂ h₃
    exact (pow_le_pow_left₀ (Real.log_nonneg h₁)
      (Real.log_le_log (by linarith) h₂.1) _).trans h₃
  filter_upwards [hp,ht.eventually hm.2] with i hi hE
  obtain ⟨hY,hf,ha,hc,H,hg,hq,hr,⟨label,hl,he⟩,ho⟩ := hi
  refine ⟨hf,ha,hc,H,hg,?_,ho,hq,hr⟩
  apply le_trans _ (Paint.count hE.1 hq label hl he)
  rw [hq]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY hm.1.le)
    (sq_nonneg _)).trans hE.2

end
end Liouville.Coeff
