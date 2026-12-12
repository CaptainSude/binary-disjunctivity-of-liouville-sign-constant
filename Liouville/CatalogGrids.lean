import Liouville.AlignedAtoms
namespace Liouville.Interval
open Windows Filter Residues OrbitPredictor
noncomputable section
variable {k d : ℕ} {X Y : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)} {a : ℝ}

def GridLaw (A : Schedule a Y) (d : ℕ) :=
  ∀ i c e : ℕ, ∀ z : ℚ, ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
    ∀ᶠ n in atTop, ∀ g w, (A.D.O c).onTiles (A.length i n) g →
      (A.D.O e).onTiles (A.length (i+1) n) w →
      ∀ u v : Finset (Band a (Y n)), Disjoint u v →
        Compare v (A.length (i+1) n) d (groupLift u g - (z:ℝ) • w) τ

theorem bins_disjoint {x K : ℕ} (f : Band a x → Fin K) {i j : Fin K} (h : i ≠ j) :
    Disjoint (bin f i) (bin f j) := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  exact h ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hp').2)

structure LiftLaw (A : Schedule P.a (X ∘ S.φ)) : Prop where
  aligned : Aligned (S := S) A
  tests : ∃ d : ℕ, 0 < d ∧ A.D.Inverse d ∧ (∀ c, SmoothClass d (A.D.O c)) ∧ GridLaw A d

variable {A : Schedule P.a (X ∘ S.φ)}

theorem LiftLaw.smooth (h : LiftLaw (S := S) A) (hm : MertensInput) :
    SmoothGrids (S := S) A hm := by
  let L := TestMenus.chosen (S := S) A.menus
  let B := L.atoms.basis hx
  intro i m K j l hj u g H s
  obtain ⟨d,hd,hi,hc,hG⟩ := h.tests
  obtain ⟨c,hs⟩ := h.aligned.source i m
  refine ⟨d,hd,hi,⟨_,hc c,?_⟩,?_⟩
  · apply Eventually.filter_mono (show (along : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
    filter_upwards [hs] with n hn
    exact ⟨_,A.pos i (B.family.chosen.φ n),hn.1,fun t => hn.2 t.val⟩
  intro τ ht hu b z w
  obtain ⟨e,he⟩ := h.aligned.generator (i+1) b
  apply Eventually.filter_mono (show (along : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
  filter_upwards [hs,B.family.chosen.mono.tendsto_atTop.eventually
    (he.and (hG i c e z τ ht hu))] with n hn hn'
  exact hn'.2 _ _ hn.1 hn'.1 _ _ (bins_disjoint (colours P.a (Nat.succ_pos K) (B.data.W.X n)) hj)

end
end Liouville.Interval
