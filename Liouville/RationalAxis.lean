import Liouville.RationalLayersInput
namespace Liouville.Subgrid
open Interval
noncomputable section
variable {G H E : Type} [Group G] [Group H] [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {S : System k G} {T : System k H} [TopologicalSpace G]
    {P : Layers S} {Q : Layers T} {logCoord : G → E} {ι : H →* G}

structure IntegralAxis (Q : Layers T) (ι : H →* G) where
  D : Direction H
  rank : ℕ
  along : ∀ t, D.line t ∈ Q.group rank
  vanishes : ∀ x ∈ Q.group (rank+1), D.χ x = 0
  period : ℕ
  pos : 0 < period
  lattice : D.line period ∈ T.lattice
  continuous : Continuous (fun t => ι (D.line t))
  C : ℝ
  nonneg : 0 ≤ C
  lip : ∀ φ ∈ T.tests, ∀ t u w, |φ (D.line t*w) - φ (D.line u*w)| ≤ C*|t-u|

theorem Embedded.axis (h : Embedded P Q logCoord ι) (hP : RationalLayers P logCoord)
    (U : RealCharacter T logCoord ι) :
    ∃ A : IntegralAxis Q ι, A.D.χ = U.χ := by
  obtain ⟨r,hr,hzero⟩ := h.last_layer hP U
  obtain ⟨x,hx,hΓ,hχ⟩ := h.lattice_witness hP U hr
  obtain ⟨z,hz⟩ := U.integral x hΓ
  have hz' : z ≠ 0 := by intro he; apply hχ; rw [hz,he,Int.cast_zero]
  obtain ⟨e,he,he1,hem,hev,hLip⟩ :=
    hP.flows ι.range h.cut r (ι x) ⟨x,rfl⟩ ((h.layer _ _).mp hx)
  choose f hf using fun t => (show ∃ y, ι y = e t from (hev t).1)
  let line := fun t => f (t/U.χ x)
  have eq (t) : ι (line t) = e (t/U.χ x) := hf _
  have hl (t u) : line (t+u) = line t * line u := by
    apply h.injective
    rw [map_mul,eq,eq,eq,add_div,hem]
  have hs (t) : U.χ (line t) = t := by
    obtain ⟨L,hL⟩ := U.linear
    rw [← hL,eq,(hev _).2.2,map_smul,smul_eq_mul,hL,div_mul_cancel₀ _ hχ]
  let D : Direction H := ⟨U.χ,U.add,line,hl,hs⟩
  have heq : line (U.χ x) = x := by
    apply h.injective
    rw [eq,div_self hχ,he1]
  have hlat : D.line z.natAbs ∈ T.lattice := by
    have h1 : D.line z ∈ T.lattice := by change line z ∈ _; rw [← hz,heq]; exact hΓ
    obtain ⟨w,hw⟩ := Int.dvd_natAbs.mpr (dvd_refl z)
    have hc : (z.natAbs:ℝ) = (z:ℝ)*w := by
      rw [← Int.cast_natCast,hw,Int.cast_mul]
    rw [hc]
    exact D.multiples _ z h1 w
  obtain ⟨K,hK,hT⟩ := h.translate
  obtain ⟨C,hC,hL⟩ := hLip K hK
  refine ⟨⟨D,r,fun t => (h.layer _ _).mpr ?_,hzero,z.natAbs,Int.natAbs_pos.mpr hz',hlat,
    ?_,C/|U.χ x|,by positivity,?_⟩,rfl⟩
  · change ι (line t) ∈ P.group r
    rw [eq]
    exact (hev _).2.1
  · have he' : (fun t => ι (D.line t)) = fun t => e (t/U.χ x) := funext eq
    rw [he']
    exact he.comp (continuous_id.div_const _)
  intro ψ hψ t u w
  obtain ⟨φ,hφ,a,ha,hψ'⟩ := hT ψ hψ
  change |ψ (line t*w)-ψ (line u*w)| ≤ _
  rw [hψ',hψ',map_mul,map_mul,eq,eq]
  apply (hL φ hφ a ha _ _ _).trans_eq
  rw [← sub_div,abs_div]
  ring

end
end Liouville.Subgrid
