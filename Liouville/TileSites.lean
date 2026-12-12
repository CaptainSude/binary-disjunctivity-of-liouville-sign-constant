import Liouville.TileBlock
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I} {δ : ℝ}

/-- Relabel the endpoints by scaled integer parts, keeping a left inverse into
the original real coordinates for the bucket and separation conditions. -/
theorem blocks (h : Aligned A) (he : Coeff.Many A E δ) (pnt : Residues.Cyclic.PrimeAsymptotics) :
    ∀ᶠ i in atTop, ∃ T : Block, Fits A E i T := by
  filter_upwards [h,he.2,A.grows.eventually (eventually_gt_atTop 0),A.abundant pnt 0 1,
    A.long,A.bands.1.eventually (eventually_ge_atTop 1)] with i hi hs hy hq hL hp
  have hscale : 1 ≤ A.L i := (one_le_pow₀ hp).trans hL
  have hpos : 0 ≤ A.L i := zero_le_one.trans hscale
  obtain ⟨Y,h₁,h₂,hsize,hl,hb⟩ := hi
  have hY : 0 < Y := by linarith
  have hQ : (A.Q i).Nonempty := by
    rw [pow_zero,one_mul] at hq
    exact card_pos.mp (show 1 ≤ (A.Q i).card by exact_mod_cast hq)
  let D := A.D i
  let U := Coeff.ends A E i
  let S := U.image (label A i)
  have hu : U ⊆ D.vertices := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (D.inside e (hs.1 he)).1
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (D.inside e (hs.1 he)).2
  have hcard : (S.card:ℝ) ≤ Y :=
    (Nat.cast_le.mpr (card_image_le.trans (card_le_card hu))).trans hsize
  let geo := (A.sites i).window
  let pos (n : ℕ) : ℝ := if h : ∃ x ∈ U, label A i x = n then h.choose else 0
  have hh (x : ℝ) (hx : x ∈ U) : pos (label A i x) = x := by
    have hn : ∃ y ∈ U, label A i y = label A i x := ⟨x,hx,rfl⟩
    unfold pos
    rw [dif_pos hn]
    obtain ⟨hm,hm'⟩ := hn.choose_spec
    apply geo.separated _ (hu hm) _ (hu hx)
    unfold label at hm'
    have a := Nat.floor_le (mul_nonneg hpos (geo.range _ (hu hm)).1)
    have b := Nat.lt_floor_add_one (A.L i*hn.choose)
    rw [hm'] at a b
    have c := Nat.floor_le (mul_nonneg hpos (geo.range _ (hu hx)).1)
    have d := Nat.lt_floor_add_one (A.L i*x)
    apply lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hscale)
    rw [← abs_of_nonneg hpos,← abs_mul,mul_sub]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  let pair (e : I) : Pair := (label A i (D.src e),label A i (D.dst e))
  let edges (k : Pair) := ((E i).filter fun e => k = (D.p e,D.q e)).image pair
  have edge (k e : Pair) : e ∈ edges k ↔ ∃ l ∈ E i, k = (D.p l,D.q l) ∧ e = pair l := by
    simp only [edges,mem_image,mem_filter,and_assoc]
    exact exists_congr (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => eq_comm)))
  have src (l) (he : l ∈ E i) : D.src l ∈ U :=
    mem_union_left _ (mem_image_of_mem _ he)
  have dst (l) (he : l ∈ E i) : D.dst l ∈ U :=
    mem_union_right _ (mem_image_of_mem _ he)
  refine ⟨⟨S,Y,hY,hcard,A.p i,geo.positive,A.Q i,hQ,geo.band,pos,?_,?_,edges,?_,?_⟩,
    rfl,rfl,h₁,h₂,rfl,hh,edge⟩
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    rw [hh x hx]
    exact hl _ (hu hx)
  · intro n hn m hm hnm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    rw [hh x hx,hh y hy]
    have hxy : x < y := lt_of_not_ge fun h =>
      hnm.not_ge (Nat.floor_mono (mul_le_mul_of_nonneg_left h hpos))
    by_contra! h
    have := geo.separated _ (hu hx) _ (hu hy) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    exact hxy.ne this
  · intro k _ e he
    obtain ⟨l,hl,rfl,rfl⟩ := (edge _ _).mp he
    exact ⟨mem_image_of_mem _ (src l hl),mem_image_of_mem _ (dst l hl)⟩
  intro k _ e he
  obtain ⟨l,hl,rfl,rfl⟩ := (edge _ _).mp he
  simp only [pair,hh _ (src l hl),hh _ (dst l hl)]
  exact hb _ (hs.1 hl)
end
end Liouville.Tile
