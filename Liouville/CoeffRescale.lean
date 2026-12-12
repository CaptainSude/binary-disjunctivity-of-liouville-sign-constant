import Liouville.CoeffModel
namespace Liouville.Coeff
open Tower Finset Filter
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {m : ℕ → ℕ} {η : ℕ → ℝ → ℝ → G}


theorem left_mem {n p q : ℕ} {e f g : ℝ → G} (sys : System P Γ)
    (h : Edge P Γ n p q e f g) (hf : f ∈ P) (hg : g ∈ P) : e ∈ P := by
  obtain ⟨hp,hq,v,hv,he⟩ := h
  have hx := sys.closed _ hf (q:ℝ) (by positivity)
  rw [he] at hx
  have hu := P.mul_mem (P.mul_mem hx (P.inv_mem hv.1))
    (P.inv_mem (sys.closed _ hg (p:ℝ) (by positivity)))
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using hu

/-- The right error after time dilation is integer-valued in the lattice
at integer times, even when the original lattice index is larger than one. -/
theorem right_integral {n p q : ℕ} {e f g : ℝ → G} (sys : System P Γ)
    (hn : 0 < n) (h : Edge P Γ n p q e f g) :
    (scale (1/(n:ℝ)) e * scale (p:ℝ) (scale (1/(n:ℝ)) g))⁻¹ *
      scale (q:ℝ) (scale (1/(n:ℝ)) f) ∈ valid P Γ 1 := by
  obtain ⟨_,_,v,hv,he⟩ := h
  rw [swap (p:ℝ) _ g,swap (q:ℝ) _ f,he,map_mul,map_mul,inv_mul_cancel_left]
  refine ⟨sys.closed _ hv.1 _ (by positivity),?_⟩
  intro k
  change v (1/(n:ℝ)*(1/((1:ℕ):ℝ)*(k:ℝ))) ∈ Γ
  rw [Nat.cast_one,div_one,one_mul]
  exact hv.2 k

theorem rescale (h : A.Lifted m η E) :
    ∃ D : Rescaled A, D.m = m ∧ D.η = η ∧ D.E = E := by
  obtain ⟨hm,hi,δ,hd,he⟩ := h
  have hp : ∀ᶠ i in atTop, 0 < m i := by
    filter_upwards [hm 0] with i ht
    simpa using ht
  have many : Many A E δ :=
    ⟨hd,he.mono (fun _ hi => ⟨hi.1,hi.2.1⟩)⟩
  let path := fun i x => scale (1/(m i:ℝ)) ((A.D i).path x * η i x)
  let left := fun i e => scale (1/(m i:ℝ)) ((A.D i).left e)
  let right := fun i e => (left i e * scale ((A.D i).p e:ℝ) (path i ((A.D i).dst e)))⁻¹ *
    scale ((A.D i).q e:ℝ) (path i ((A.D i).src e))
  refine ⟨⟨E,δ,many,m,hm,η,hi,path,left,right,fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_,?_⟩,
    rfl,rfl,rfl⟩
  · filter_upwards [he,hp] with i hh hm x hx
    have hv : x ∈ (A.D i).vertices := by
      rcases mem_union.mp hx with hs|ht
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hs
        exact ((A.D i).inside _ (hh.1 he)).1
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      exact ((A.D i).inside _ (hh.1 he)).2
    exact M.sys.closed _ (P.mul_mem ((A.sites i).paths x hv) (hi i x).1) _ (by positivity)
  · filter_upwards [he,hp] with i hh hm e hx
    have hs := hh.1 hx
    obtain ⟨hu,hv⟩ := (A.D i).inside e hs
    have hL := left_mem M.sys ((A.sites i).edges e hs)
      ((A.sites i).paths _ hu) ((A.sites i).paths _ hv)
    exact M.sys.closed _ hL _ (by positivity)
  · filter_upwards [he,hp] with i hh hm e hx
    exact right_integral M.sys hm (hh.2.2 e hx)
  exact Eventually.of_forall fun _ _ _ _ => (mul_inv_cancel_left _ _).symm

namespace Rescaled
variable (D : Rescaled A)

theorem length_one (A : M.Sequence I) : ∀ᶠ i in atTop, 1 ≤ A.L i := by
  filter_upwards [A.long,A.bands.1.eventually (eventually_ge_atTop 1)] with i hl hp
  exact (one_le_pow₀ hp).trans hl

theorem large : Huge A.Y D.R := by
  intro s
  filter_upwards [D.huge s,length_one A] with i hm hl
  exact hm.trans (Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) hl))

theorem width_bounds : ∀ᶠ i in atTop, 0 < D.R i ∧ (D.R i:ℝ) ≤ D.width i := by
  filter_upwards [D.large 0,length_one A] with i hr hl
  exact ⟨by simpa using hr,Nat.floor_le (mul_nonneg (Nat.cast_nonneg _)
    (zero_le_one.trans hl))⟩

theorem net : ∀ᶠ i in atTop, ∀ e ∈ D.E i, ∀ t : ℝ,
    |(A.D i).q e*t/D.width i - (A.D i).src e| ≤ 1 →
      Tower.Closure.box M.coord A.ε (D.left i e t) := by
  filter_upwards [D.many.2] with i he e hx t ht
  rw [D.left_eq]
  apply (A.sites i).net e (he.1 hx) (1/(D.m i:ℝ)*t)
  rw [show ((A.D i).q e:ℝ)*(1/(D.m i:ℝ)*t)/A.L i =
      (A.D i).q e*t/D.width i by unfold width; simp only [div_eq_mul_inv,mul_inv]; ring]
  exact ht

end Rescaled
end
end Liouville.Coeff
