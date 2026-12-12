import Liouville.LaunchBase
namespace Liouville.Launch
open Finset Sliding Tower Collision
noncomputable section
open scoped Classical

variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {X H : ℕ} {S Q : Finset ℕ} {p ε : ℝ} {w : ℕ → Phase G}

def links (M : Model P Γ) (ε : ℝ) (H : ℕ) (p : ℝ) (w : ℕ → Phase G)
    (S Q : Finset ℕ) :=
  ((S ×ˢ Q) ×ˢ (S ×ˢ Q)).filter fun e => legal M ε H p w e.1 e.2

theorem mem_links {e : Pair × Pair} :
    e ∈ links M ε H p w S Q ↔
      ((e.1.1 ∈ S ∧ e.1.2 ∈ Q) ∧ (e.2.1 ∈ S ∧ e.2.2 ∈ Q)) ∧
        legal M ε H p w e.1 e.2 := by
  simp only [links,mem_filter,mem_product]

theorem label_site (hp : 0 < H) (x : ℕ) : ⌊length H * site H x⌋₊ = x := by
  have hl : 0 < length H := by unfold length; positivity
  rw [site,mul_div_cancel₀ _ hl.ne',Nat.floor_natCast]

theorem site_injective (hp : 0 < H) : Function.Injective (site H) :=
  Function.LeftInverse.injective (f:=site H) (g:=fun t => ⌊length H*t⌋₊) (label_site hp)

theorem site_loc (hs : Spaced X H S) (hp : 0 < H) (x : ℝ) (hx : x ∈ S.image (site H)) :
    size X H ≤ x ∧ x ≤ 2*size X H := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hl,hr⟩ := mem_Ico.mp (hs.inside hu)
  have hd : 0 < length H := by unfold length; positivity
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) hd.le,?_⟩
  unfold size site
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u ≤ 2*X)) hd.le

theorem site_separated (hs : Spaced X H S) (hp : 0 < H) (x : ℝ) (hx : x ∈ S.image (site H))
    (y : ℝ) (hy : y ∈ S.image (site H)) (hlt : |x-y| < 1) : x = y := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have hd : 0 < length H := by unfold length; positivity
  have gap (x y) (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : site H x+1 ≤ site H y := by
    unfold site
    rw [le_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne',one_mul]
    unfold length
    exact_mod_cast hs.apart x hx y hy h
  rcases lt_trichotomy u v with h|rfl|h
  · linarith only [gap u v hu hv h,(abs_lt.mp hlt).1]
  · rfl
  linarith only [gap v u hv hu h,(abs_lt.mp hlt).2]

theorem height_scale (hY : 10 ≤ size X H) :
    size X H ≤ height X H ∧ (height X H:ℝ) ≤ 2*size X H := by
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith : 0 ≤ size X H)).le.trans
    (by linarith)⟩

/-- A finite graph with the original ordered pair labels and the exact
normalization needed for both the tower and the tile coordinates. -/
structure Built (M : Model P Γ) (ε : ℝ) (X H : ℕ) (p : ℝ)
    (w : ℕ → Phase G) (S Q : Finset ℕ) where
  D : Network ℝ (Pair × Pair) G
  region : M.Region D (height X H) Q p (length H) ε
  vertices : D.vertices = S.image (site H)
  edges : D.edges = links M ε H p w S Q
  path : ∀ y, D.path y = (w ⌊length H*y⌋₊).path
  aligned : ∀ e ∈ D.edges, bucket p (D.src e) (D.q e) = bucket p (D.dst e) (D.p e)
  size : (D.vertices.card:ℝ) ≤ Launch.size X H
  loc : ∀ x ∈ D.vertices, Launch.size X H ≤ x ∧ x ≤ 2*Launch.size X H
  range : ∀ x ∈ D.vertices, (height X H:ℝ)/2 ≤ x
  scale : Launch.size X H ≤ height X H ∧ (height X H:ℝ) ≤ 2*Launch.size X H
  src : ∀ e, D.src e = site H e.1.1
  dst : ∀ e, D.dst e = site H e.2.1
  p_eq : ∀ e, D.p e = e.2.2
  q_eq : ∀ e, D.q e = e.1.2

theorem build (hb : band p Q) (hs : Spaced X H S) (hp : 0 < H)
    (hY : 10 ≤ size X H) (hw : ∀ x ∈ S, (w x).path ∈ P)
    (hcard : (S.card:ℝ) ≤ size X H) : Nonempty (Built M ε X H p w S Q) := by
  let F := links M ε H p w S Q
  have laws (e) (he : e ∈ F) : pairLaw M ε H w e.1 e.2 := (mem_links.mp he).2.2.2
  unfold pairLaw at laws
  choose! l hl using laws
  have inside (e) (he : e ∈ F) :
      site H e.1.1 ∈ S.image (site H) ∧ site H e.2.1 ∈ S.image (site H) := by
    obtain ⟨⟨hx,_⟩,⟨hy,_⟩⟩ := (mem_links.mp he).1
    exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  let D : Network ℝ (Pair × Pair) G :=
    ⟨fun e => site H e.1.1,fun e => site H e.2.1,fun e => e.2.2,fun e => e.1.2,
      l,fun y => (w ⌊length H*y⌋₊).path,S.image (site H),F,inside⟩
  have hloc : ∀ x ∈ D.vertices, size X H ≤ x ∧ x ≤ 2*size X H := site_loc hs hp
  have hscale := height_scale hY
  have hrange (x) (hx : x ∈ D.vertices) : (height X H:ℝ)/2 ≤ x := by
    linarith only [hscale.2,(hloc x hx).1]
  have halign (e) (he : e ∈ D.edges) :
      bucket p (D.src e) (D.q e) = bucket p (D.dst e) (D.p e) := (mem_links.mp he).2.1
  have hc : (D.vertices.card:ℝ) ≤ size X H :=
    (Nat.cast_le.mpr (show D.vertices.card ≤ S.card from card_image_le)).trans hcard
  refine ⟨⟨D,?_,rfl,rfl,fun _ => rfl,halign,hc,hloc,hrange,hscale,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
  have hband (r) (hr : r ∈ Q) : p ≤ r ∧ (r:ℝ) ≤ 2*p := by
    obtain ⟨_,hr,hr'⟩ := (hb.2.2 r).mp hr
    exact ⟨hr,hr'.le⟩
  have hlabels (e) (he : e ∈ D.edges) : D.p e ∈ Q ∧ D.q e ∈ Q :=
    ⟨(mem_links.mp he).1.2.2,(mem_links.mp he).1.1.2⟩
  have hnonneg (x) (hx : x ∈ D.vertices) : 0 ≤ x :=
    (by linarith : 0 ≤ size X H).trans (hloc x hx).1
  have hwindow : ClusterPack.Window D.vertices Q p (height X H) := by
    refine ⟨hb.1,hband,?_,site_separated hs hp⟩
    exact fun x hx => ⟨hnonneg x hx,(hloc x hx).2.trans
      (mul_le_mul_of_nonneg_left hscale.1 (by norm_num))⟩
  refine ⟨hwindow,fun r hr => ((hb.2.2 r).mp hr).1,hlabels,?_,
    fun e he => (mem_links.mp he).2.2.1,?_,?_,?_,?_⟩
  · intro e _ f _ h₁ h₂ h₃ h₄
    exact Prod.ext (Prod.ext (site_injective hp h₁) h₄) (Prod.ext (site_injective hp h₂) h₃)
  · intro e he
    obtain ⟨ha,hb'⟩ := D.inside e he
    obtain ⟨hp,hq⟩ := hlabels e he
    exact bucket_near hb.1 (hband _ hq) (hband _ hp) (hnonneg _ ha)
      (hnonneg _ hb') (halign e he)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    change (w ⌊length H*site H u⌋₊).path ∈ P
    rw [label_site hp]
    exact hw u hu
  · intro e he
    change Edge P Γ 1 e.2.2 e.1.2 (l e)
      (w ⌊length H*site H e.1.1⌋₊).path (w ⌊length H*site H e.2.1⌋₊).path
    rw [label_site hp,label_site hp]
    exact (hl e he).1
  exact fun e he => (hl e he).2

end
end Liouville.Launch
