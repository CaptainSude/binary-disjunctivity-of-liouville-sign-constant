import Liouville.AlignedAtoms
namespace Liouville.Interval
open Fit Generated Filter Windows Residues OrbitPredictor
noncomputable section

theorem Catalog.merge (D : Catalog) (i j : ℕ) :
    ∃ c, ∀ W, D.menu i W ∪ D.menu j W ⊆ D.menu c W := by
  obtain ⟨c,h⟩ := D.combine i j 1
  refine ⟨c,fun W g hg q => ?_⟩
  rcases hg with hg|hg
  · obtain ⟨f,hf,he⟩ := hg q
    refine ⟨_,h _ (D.zero _) f hf 1 abs_one,fun t ht => ?_⟩
    rw [he t ht,update,Pi.zero_apply,one_mul,zero_add,clip_fixed ((D.O i).bounded _ hf t)]
  obtain ⟨f,hf,he⟩ := hg q
  refine ⟨_,h f hf _ (D.zero _) 1 abs_one,fun t ht => ?_⟩
  rw [he t ht,update,Pi.zero_apply,mul_zero,add_zero,clip_fixed ((D.O j).bounded _ hf t)]

theorem Catalog.fit_probe (D : Catalog) (i j : ℕ) (η : ℝ) (N : ℕ) :
    ∃ c, ∀ W w f, w ∈ D.menu i W → Reach (insert w (D.menu j W)) η N f →
      f ∈ D.menu c W := by
  obtain ⟨e,he⟩ := D.merge i j
  obtain ⟨c,hc⟩ := D.close e η N
  refine ⟨c,fun W w f hw hr => hc W f ?_⟩
  clear hc
  induction hr with
  | start => exact .start _
  | step _ hg hs ih =>
    apply Reach.step ih _ hs
    apply he
    rcases hg with rfl|hg
    · exact Or.inl hw
    exact Or.inr hg

theorem Catalog.realFormula {D : Catalog} {H : ℕ → ℕ} (hp : D.Products)
    (g : ℕ → Rows) (hg : ∀ i, D.HasScale H (g i)) (u : Formula ℝ) :
    D.HasScale H (eval g id u) := by
  induction u with
  | atom i => exact hg i
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact HasScale.mul hp ha hb
  | scale r _ h => exact h.smul r
  | cut _ h =>
    obtain ⟨c,hc⟩ := h.clip
    exact of_tiles hc

variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
  {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
  {A : Schedule P.a (X ∘ S.φ)}

theorem Aligned.any_row (h : Aligned (S := S) A) :
    let L := TestMenus.chosen (S := S) A.menus
    let B := L.atoms.basis hx
    ∀ x ∈ B.data.B, ∃ c, ∀ᶠ n in atTop,
      (A.D.O c).onTiles (A.length 0 (B.family.chosen.φ n)) (B.data.v x n) := by
  intro L B x hx'
  have hg (j : ℕ) : A.D.HasScale (A.length 0) (B.g j) := by
    have ht := h.selected 0 j
    simpa only [Basis.selected,Nat.zero_le,if_true] using ht
  obtain ⟨u,hu⟩ := x.property
  have hv := Catalog.realFormula h.products B.g hg u
  rw [hu] at hv
  obtain ⟨c,hc⟩ := hv.clip
  suffices ht : ∀ᶠ n in atTop, (A.D.O c).onTiles (A.length 0 n) (x.val n) from
    ⟨c,B.family.chosen.mono.tendsto_atTop.eventually ht⟩
  filter_upwards [hc] with n hn
  have he : clipRow x.val n = x.val n := funext fun t => clip_fixed (hx' n t)
  rwa [he] at hn

end
end Liouville.Interval
