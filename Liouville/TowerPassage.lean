import Liouville.TowerAbsorb
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical

variable {X : State D P Γ}

def Usable (X : State D P Γ) (U : Layers X.A J) (r : ℕ) :=
  ∃ C : ∀ x, x ∈ U.R (2*J) → Cluster P Γ X.M r (X.current x),
    ∀ i ∈ X.A.links, i ∈ U.Q → ∀ (hx : D.src i ∈ U.R (2*J))
      (hy : D.dst i ∈ U.R (2*J)),
      Copy (C (D.src i) hx) (C (D.dst i) hy) (D.p i) (D.q i) (D.left i)

theorem Usable.front {U : Layers X.A J} (h : Usable X U r) {i : ℕ} (hi : i+1 ≤ 2*J) :
    Ready X (U.front i) r := by
  obtain ⟨C,hC⟩ := h
  refine ⟨fun v => C v.val (U.nested hi v.property),?_⟩
  intro j
  obtain ⟨ha,hq,hs,ht⟩ := mem_filter.mp j.property
  exact hC j.val ha hq (U.nested hi hs) (U.nested hi ht)

def Passage (X : State D P Γ) (L J : ℕ) (β ρ τ W : ℝ) :=
  ∃ (r : ℕ) (U : Layers X.A J), L ≤ r ∧
    β*X.A.verts.card ≤ (U.R 0).card ∧
    ρ + ((X.A.links \ U.Q).card:ℝ) ≤ τ/8 * (β*X.A.verts.card) * W ∧
    Usable X U r

theorem Passage.alternative (h : Passage X L J β ρ τ W)
    (hg : Growth D Y W K τ ρ) (hy : 0 < Y) (hw : 0 < W)
    (hk : 0 < K) (ht : τ ≤ K) (hτ : 0 < τ) (he : 0 < ξ) (hξ : ξ ≤ 1)
    (hb : 4*K*β ≤ ξ*τ) (hβ : 0 < β) (hd : τ ≤ X.A.density W)
    (hj : 0 < J) (hJ : 16*K ≤ J*τ) : Alternative X L ξ W := by
  obtain ⟨r,U,hr,h₀,hq,hu⟩ := h
  have hv : (X.A.verts.card:ℝ) ≤ 2*Y :=
    (Nat.cast_le.mpr (card_le_card X.A.vsub)).trans hg.size
  have hp : 0 < (X.A.verts.card:ℝ) := by
    by_contra! h
    have ha := hτ.trans_le hd
    rw [Part.density,le_antisymm h (Nat.cast_nonneg _),zero_mul,div_zero] at ha
    exact lt_irrefl _ ha
  have hm := mul_pos hβ hp
  have ht' : K*X.A.verts.card ≤ J*(τ*Y/8) := by
    linarith only [mul_le_mul_of_nonneg_left hv hk.le,mul_le_mul_of_nonneg_right hJ hy.le]
  obtain ⟨i,hi,hw'⟩ := thin hj U.inside hk ht'
  have ha := (U.frontier hi hg hy hw hk hw').trans (add_le_add_left hq _)
  have hl : β*X.A.verts.card ≤ (U.front i).verts.card :=
    h₀.trans (Nat.cast_le.mpr (card_le_card (U.nested (Nat.zero_le (i+1)))))
  rcases le_total (β*X.A.verts.card) ((U.back i).verts.card:ℝ) with hb'|hb'
  · exact Or.inr (U.separate i hτ hd hw hm hl hb' ha)
  exact Or.inl ⟨U.front i,U.inside _,filter_subset _ _,r,hr,hu.front (by omega),
    U.absorb i hg hy hw hk ht hτ hd he hξ hb hm hl hb' ha⟩
end
end Liouville.Tower
