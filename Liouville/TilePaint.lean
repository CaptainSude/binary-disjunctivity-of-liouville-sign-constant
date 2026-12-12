import Liouville.TileMesh
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D C B n i : ℕ} {δ : ℝ}
variable {T : Block} {key : ℕ → ℕ → Key b}
namespace Palette
variable (p : Palette T (grid n) key) (hn : 0 < n) (f : Models b D) (C : ℕ)


theorem colored (hn : 0 < n) (h : T.Connect (grid n) key f C) :
    (p.graph f C hn).Colored := by
  constructor
  · intro x hx t ht
    obtain ⟨i,hi,h₁,h₂⟩ := grid_cover hn ht
    obtain ⟨v,hv⟩ := p.covered x hx i hi
    refine ⟨v,i,p.mem_pieces.mpr ⟨hi,hv⟩,?_,?_⟩
    · exact (add_le_of_le_sub_left h₁)
    exact (sub_le_iff_le_add'.mp h₂)
  intro k hk e he v w i hi j hj t ht ht'
  obtain ⟨hi,hv⟩ := p.mem_pieces.mp hi
  obtain ⟨hj,hw⟩ := p.mem_pieces.mp hj
  let a := center T.Y (T.pos e.1)
  let b := center T.Y (T.pos e.2)
  change t ∈ Set.Icc (a+(grid n).left i) (a+(grid n).right i) at ht
  change t+Collision.shift T.Y k ∈ Set.Icc (b+(grid n).left j) (b+(grid n).right j) at ht'
  change (v,w) ∈ p.pairs f C
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change matchBoth f C (p.code v) (p.code w)
  rw [← hv,← hw]
  obtain ⟨ht₁,ht₂⟩ := ht
  obtain ⟨ht₃,ht₄⟩ := ht'
  exact h k hk e he i hi j hj (t-a) ⟨by linarith,by linarith⟩
    (t+Collision.shift T.Y k-b) ⟨by linarith,by linarith⟩ (by dsimp [a,b]; ring)

theorem fine (hn : 0 < n) (hf : 1/T.Y^B ≤ (2:ℝ)/5/n) :
    Graph.Fine (p.mesh f C hn) B := by
  intro v x hx i hi
  exact hf.trans (grid_width hn i).ge

theorem labels (hn : 0 < n) (hf : Fits A E i T) :
    ∃ label : ℝ → ℕ, Set.InjOn label (↑(Coeff.ends A E i)) ∧
      ∀ e ∈ E i, (label ((A.D i).src e),label ((A.D i).dst e)) ∈
        (p.graph f C hn).edges ((A.D i).p e,(A.D i).q e) := by
  obtain ⟨_,_,_,_,_,hpos,he⟩ := hf
  refine ⟨label A i,?_,fun e h => (he _ _).mpr ⟨e,h,rfl,rfl⟩⟩
  intro x hx y hy he
  exact (hpos _ hx).symm.trans ((congrArg T.pos he).trans (hpos _ hy))
end Palette
end
end Liouville.Tile
