import Liouville.NestedWidths
import Liouville.CatalogFormula
namespace Liouville.Interval
open Filter Residues OrbitPredictor Generated
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    (A : Schedule P.a (X ∘ S.φ))

structure Aligned : Prop where
  products : A.D.Products
  seed : ∃ c, ∀ᶠ n in atTop, (A.D.O c).onTiles (A.length 0 n) (P.g (S.φ n))
  nested : ∀ i j, i ≤ j → ∀ n, A.length i n ∣ A.length j n
  fits : ∀ i, ∀ᶠ n in atTop, ∀ p : Band P.a (X (S.φ n)), A.length (i+1) n ≤ p.val * A.length i n

variable {A}

theorem Aligned.selected (h : Aligned (S := S) A) (i j : ℕ) :
    let L := TestMenus.chosen (S := S) A.menus
    A.D.HasScale (A.length i) ((L.atoms.basis hx).selected L.depth i j) := by
  intro L
  rw [Basis.selected]
  split
  · rename_i hi
    have he : L.entries j = (0,P.g ∘ S.φ) ∨
        ∃ c, ∀ n, (L.entries j).2 n ∈ A.menus.menu (L.depth j) c n :=
      (TestMenus.library (S := S) A.menus).choose_spec.2 j
    rcases he with he | ⟨c,hc⟩
    · have hd : L.depth j = 0 := congrArg Prod.fst he
      have hg : (L.atoms.basis hx).g j = P.g ∘ S.φ := congrArg Prod.snd he
      rw [hg,show i = 0 by omega]
      obtain ⟨c,hc⟩ := h.seed
      exact Catalog.of_tiles hc
    exact Catalog.of_tiles (c := c) (Eventually.of_forall fun n =>
      Catalog.refine_tiles (A.pos _ _) (h.nested _ _ hi n) (hc n))
  exact Catalog.zero_scale _ _

theorem Aligned.generator (h : Aligned (S := S) A) (i m : ℕ) :
    let L := TestMenus.chosen (S := S) A.menus
    let B := L.atoms.basis hx
    ∃ c, ∀ᶠ n in atTop, (A.D.O c).onTiles (A.length i n) ((B.generator L.depth i m).val n) := by
  intro L B
  exact (Catalog.formula h.products (B.selected L.depth i) (h.selected i) (enumerate m)).clip

theorem Aligned.source (h : Aligned (S := S) A) (i m : ℕ) :
    let L := TestMenus.chosen (S := S) A.menus
    let B := L.atoms.basis hx
    ∃ c, ∀ᶠ n in atTop,
      (A.D.O c).onTiles (A.length i (B.family.chosen.φ n)) (B.data.v (B.generator L.depth i m) n) ∧
      ∀ p : Band P.a (B.data.W.X n), A.length (i+1) (B.family.chosen.φ n) ≤
        p.val * A.length i (B.family.chosen.φ n) := by
  intro L B
  obtain ⟨c,hc⟩ := h.generator i m
  exact ⟨c,B.family.chosen.mono.tendsto_atTop.eventually (hc.and (h.fits i))⟩

end
end Liouville.Interval
