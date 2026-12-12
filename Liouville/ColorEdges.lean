import Liouville.ColorWindows
namespace Liouville.Collision.Layout
open Finset Filter Topology
noncomputable section
variable (A : Layout)

/-- Each graph edge contributes to compatible color pairs. Contributions
are normalized by the same factor as the overlap integrals. -/
def EdgeCover (c : ℝ) :=
  ∃ (N : ℕ) (b : ℝ) (w : Fin N → Fin A.V × Fin A.V → ℝ),
    c ≤ N*b ∧ (∀ i, b ≤ ∑ e ∈ A.pairs, w i e) ∧
    ∀ e ∈ A.pairs, (∑ i, w i e) ≤ A.overlap e

theorem EdgeCover.total {A : Layout} {c : ℝ} (h : A.EdgeCover c) :
    c ≤ ∑ e ∈ A.pairs, A.overlap e := by
  obtain ⟨N,b,w,hc,hb,hw⟩ := h
  have hu := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at hu
  exact hc.trans (hu.trans (sum_le_sum hw))

def Neighbors (d : ℕ) :=
  ∃ predict : Fin A.V → Fin d → Fin A.V,
    ∀ e ∈ A.pairs, ∃ i, e.2 = predict e.1 i

theorem Neighbors.degree {A : Layout} {d : ℕ} (h : A.Neighbors d) (v : Fin A.V) :
    ((A.pairs.filter fun e => e.1 = v).card : ℝ) ≤ d := by
  obtain ⟨f,hf⟩ := h
  have hs : A.pairs.filter (fun e => e.1 = v) ⊆ univ.image (fun i => (v,f v i)) := by
    rintro ⟨u,w⟩ he
    obtain ⟨hu,rfl⟩ := mem_filter.mp he
    obtain ⟨i,hi⟩ := hf _ hu
    exact mem_image.mpr ⟨i,mem_univ _,Prod.ext rfl hi.symm⟩
  exact_mod_cast (card_le_card hs).trans (card_image_le.trans (by simp))

def Estimates (K ε r : ℝ) :=
  ∀ e ∈ A.pairs, A.overlap e ≤ K*(A.mass e.1*A.mass e.2) +
    ε*Real.sqrt (A.mass e.1*A.mass e.2) + r

def Regime (G : ℕ → Layout) :=
  ∃ (d : ℕ) (K c : ℝ) (ε r : ℕ → ℝ), 0 < d ∧ 0 < K ∧ 0 < c ∧
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun n => ((G n).pairs.card:ℝ)*r n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 ≤ ε n ∧ (G n).Neighbors d ∧ (G n).EdgeCover c ∧
      (G n).Estimates K (ε n) (r n)

theorem Regime.collision {G : ℕ → Layout} (h : Regime G) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n in atTop, (G n).Shared τ := by
  obtain ⟨d,K,c,ε,r,hd,hk,hc,he,hr,hu⟩ := h
  let τ := c/(4*K*d)
  have ht : K*(d*(2*τ)) = c/2 := by unfold τ; field_simp; ring
  have hl := (he.mul_const (d:ℝ)).add hr
  rw [zero_mul,zero_add] at hl
  refine ⟨τ,by unfold τ; positivity,?_⟩
  filter_upwards [hu,hl.eventually (gt_mem_nhds (half_pos hc))] with n hn hb
  obtain ⟨hp,hg,hb',hm⟩ := hn
  apply (G n).shared hk.le (Nat.cast_nonneg d) hp (by unfold τ; positivity) ⟨hg.degree,hm⟩
  rw [ht]
  exact lt_of_lt_of_le (by linarith only [hb]) hb'.total

end
end Liouville.Collision.Layout
