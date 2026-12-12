import Liouville.TileProfile
namespace Liouville.Tile
open Tower Finset Filter
noncomputable section

variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b d : ℕ} {R : ℕ → ℕ} {W : ℕ → ℝ}
  {a : Fin b → Coeff.Field ℝ} {z : Coeff.Field ℝ}

/-- The same exponent works for all block coordinates and for every
choice of a block fitting the graph at the given index. -/
theorem profile_regular
    (hr : Coeff.Huge A.Y R)
    (hw : ∀ᶠ i in atTop, 0 < W i ∧ W i ≤ 2*R i)
    (hl : ∀ j, Coeff.Level (Coeff.ends A E) d (a j))
    (hc : ∀ j, Coeff.Controlled A.Y R (Coeff.ends A E) (a j))
    (hz : Coeff.Level (Coeff.ends A E) (d+d) z)
    (hv : Coeff.Controlled A.Y R (Coeff.ends A E) z) :
    ∃ B : ℕ, ∀ᶠ i in atTop, ∀ T : Block, Fits A E i T → ∀ x ∈ T.S,
      Regular (T.Y^B) (point (W i) (T.pos x) T.Y
        (fun j => a j i (T.pos x)) (z i (T.pos x))) := by
  choose B hB using fun j => speed_control A.grows hr (hl j) (hc j)
  obtain ⟨C,hC⟩ := speed_control A.grows hr hz hv
  let N := max (univ.sup B) C
  refine ⟨2*N,?_⟩
  filter_upwards [hw,eventually_all.mpr hB,hC,A.grows.eventually (eventually_ge_atTop 4)]
    with i hi hB' hC' hY T fit x hx
  obtain ⟨_,_,hu,hl,hs,hpos,_⟩ := fit
  have hv : T.pos x ∈ Coeff.ends A E i := by
    rw [hs] at hx
    obtain ⟨u,hh,rfl⟩ := mem_image.mp hx
    rwa [hpos _ hh]
  have hy : 1 ≤ T.Y := by linarith
  have hbound (k : ℕ) (hk : k ≤ N) : (A.Y i:ℝ)^k ≤ T.Y^(2*N) := by
    have ht : (A.Y i:ℝ) ≤ T.Y^2 := by nlinarith
    rw [pow_mul]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ (A.Y i:ℝ)) hk).trans
      (pow_le_pow_left₀ (by positivity) ht _)
  have ha (j : Fin b) := hbound (B j) ((le_sup (mem_univ j)).trans (le_max_left _ C))
  have hc' := hbound C (le_max_right _ _)
  obtain ⟨hp,hq⟩ := T.loc x hx
  have ht := T.positive.trans_le hp
  intro t s h₁ h₂
  have he (j : Fin b) := hB' j _ hv _ _ _ t s hi.1 hi.2 ht hq hy hu h₁ h₂
  have hf := hC' _ hv _ _ _ t s hi.1 hi.2 ht hq hy hu h₁ h₂
  exact ⟨fun j => (he j).1.trans (ha j),fun j => (he j).2.1.trans (ha j),
    fun j => (he j).2.2.1.trans (mul_le_mul_of_nonneg_right (ha j) (abs_nonneg _)),
    fun j => (he j).2.2.2.trans (mul_le_mul_of_nonneg_right (ha j) (abs_nonneg _)),
    hf.2.2.2.trans (mul_le_mul_of_nonneg_right hc' (abs_nonneg _))⟩

end
end Liouville.Tile
