import Liouville.LaunchStage
import Liouville.LaunchMask
import Liouville.LaunchTrim
import Liouville.LaunchEdges
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {F : Set Row} {q d k : ℕ} {S : Finset ℕ}
  {p η δ ε : ℝ} {L : Finset (Test d)}

/- Pigeonhole the residues after trimming the set of sites. -/
omit [Group G] in
private theorem common_residue (D : Sieve.Packet S η) (hq : 0 < q)
    (w : ℕ → Phase G) (hw : ∀ x ∈ S, reads q x (w x) (D.row x))
    {E : Finset Pair} (he : E ⊆ D.selected)
    (hc : η*δ*size D.X D.H*D.chosen.card ≤ (E.card:ℝ)) :
    ∃ (r : ℕ) (E' : Finset Pair), E' ⊆ E ∧
      (η*δ/q)*size D.X D.H*D.chosen.card ≤ (E'.card:ℝ) ∧
      ∀ a ∈ E', hit D.H q sign η w a r := by
  choose! f hf hg using (fun a ha => selected_hit D hq w hw a (he ha))
  let R (r : ℕ) := E.filter fun a => f a = r
  have hs : (∑ _r ∈ range q, (η*δ/q)*size D.X D.H*D.chosen.card) ≤
      ∑ r ∈ range q, ((R r).card:ℝ) := by
    rw [sum_const,card_range,nsmul_eq_mul,← Nat.cast_sum]
    have ht : (∑ r ∈ range q, (R r).card) = E.card :=
      (card_eq_sum_card_fiberwise (s := E) (t := range q) (f := f)
        (fun a ha => mem_range.mpr (hf a ha))).symm
    rw [ht,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    exact hc
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hq.ne') hs
  refine ⟨r,R r,filter_subset _ _,hr,?_⟩
  intro a ha
  obtain ⟨ha', h⟩ := mem_filter.mp ha
  exact h ▸ hg a ha'

/-- Select a common residue and apply the local sieve to construct one stage. -/
theorem stage {N : ℕ} (A : Scheme M F d q η) (D : Sieve.Packet S η)
    (hδ : 0 < δ) (hq : 0 < q) (hm : δ*D.X < (S.card:ℝ)*D.H)
    (hf : ∀ x ∈ S, D.row x ∈ F) (hbig : 1 ≤ η*δ*size D.X D.H)
    (hb : band p D.chosen) (hu : 10 ≤ (D.H:ℝ)/p) (hy : 10 ≤ size D.X D.H)
    (hN : N ≤ span D.H p) (hk : 0 < k)
    (hn : 2*(k:ℝ) ≤ (η*δ/q)/1000*D.chosen.card)
    (ho : Outside L D.X D.H p (η*δ/q)) (hl : SieveAt M A.W q η ε k N L) :
    Nonempty (Stage M A.W q η ε (fraction (η*δ/q) k) D.X D.H p S D.chosen) := by
  obtain ⟨T,ht,hcard,E,he,hsub,hc⟩ := trim D hδ hm hbig
  letI : Nonempty (Phase G) := ⟨⟨1,0⟩⟩
  choose! w hw hr using (fun x hx => A.decode _ (hf x hx) x)
  obtain ⟨r,E',hes,hsize,hhit⟩ := common_residue D hq w hr he hc
  have hsp := D.space.sub ht
  have hw' : ∀ x ∈ T, w x ∈ A.W := fun x hx => hw x (ht hx)
  obtain ⟨B⟩ := build (M := M) (ε := ε) (w := w) hb hsp D.pos hy
    (fun x hx => A.paths _ (hw' x hx)) hcard
  refine ⟨⟨D.pos,T,ht,hsp,w,hw',fun x hx =>
    ⟨D.row x,hr x (ht hx),D.corr x (ht hx)⟩,B,?_⟩⟩
  rw [B.edges]
  have ha : 0 < η*δ/q := div_pos (mul_pos D.threshold hδ) (Nat.cast_pos.mpr hq)
  exact plentiful hsp hb hu hy hN ha hk hn hsize (hes.trans hsub) hw' hhit ho hl
end
end Liouville.Launch
