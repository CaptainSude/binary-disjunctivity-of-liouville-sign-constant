import Liouville.LaunchFamily
import Liouville.LaunchMixture
namespace Liouville.Launch
open Finset Sliding Fit Tower Collision NilCatalog
noncomputable section

variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {x H q D : ℕ} {η : ℝ}

private theorem weighted_close {v y z : Row} (he : 0 < η) (hp : 0 < H)
    (hs : η*H ≤ |localSum H x y|)
    (ha : ∀ i < H, |y i - v (x+1+i)*z i| ≤ η/4) :
    η/2*H < |∑ i ∈ range H, sign (x+1+i)*v (x+1+i)*z i| := by
  let T := ∑ i ∈ range H, sign (x+1+i)*v (x+1+i)*z i
  have h : |localSum H x y - T| ≤ H*(η/4) := by
    unfold localSum T
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have hb (i) (hi : i ∈ range H) :
        |sign (x+1+i)*y i - sign (x+1+i)*v (x+1+i)*z i| ≤ η/4 := by
      rw [mul_assoc,← mul_sub,abs_mul,Residues.sign_abs,one_mul]
      exact ha _ (mem_range.mp hi)
    simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range H) _ (η/4) hb
  change η/2*H < |T|
  linarith only [h,hs,abs_sub_abs_le_abs_sub (localSum H x y) T,
    mul_pos he (Nat.cast_pos.mpr hp)]

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY MalcevModel.group
variable {B : OrbitCharts} {m : MalcevModel B} {f : B.Y → ℝ} {K : ℝ}

/-- Any forbidden horizontal character would yield a detectable
lower-dimensional correlation on the original interval. -/
theorem horizontal (R : QuotientChart m D M) (h : FactorInput)
    (hk : 0 ≤ K) (hf : Observable K f) (he : 0 < η) (hq : 0 < q) :
    HorizontalTests M (family R f) m.dim q η := by
  intro a ha b c
  obtain ⟨k,N,L,hL⟩ := h B m K f hk hf _ (R.tor a ha) b c (η/4) (by positivity)
  refine ⟨max N 1,budget L k (η/2) (half_pos he) hq,?_⟩
  intro H hH x u hu y hr hs hclean p hp hhor
  have hpos : 0 < H := (le_max_right _ _).trans hH
  have hl : 0 < length H := by unfold length; positivity
  obtain ⟨g,hg,hpath,hrow⟩ := hu
  rw [hpath] at hp
  have hh : Horizontal p (Set.Icc (x:ℝ) (x+H:ℝ)) b c := by
    obtain ⟨s,t,hs,ht,hp,hi,hb⟩ := hhor
    refine ⟨s,t,hs,ht,hp,hi,?_⟩
    rintro r ⟨hr,hu⟩
    apply hb
    rw [Priming.mem_window hl,site,mul_div_cancel₀ _ hl.ne',abs_of_nonneg (sub_nonneg.mpr hr)]
    unfold length
    linarith only [hu,Nat.cast_nonneg (α:=ℝ) H]
  obtain ⟨z,hz,hz'⟩ := hL H ((le_max_left _ _).trans hH) x g hg p hp hh
  obtain ⟨w,hw,hread⟩ := hr
  let v : Row := fun i => w (i%q)
  have hper (i j) (hij : i%q = j%q) : v i = v j := congrArg w hij
  have hv (i) : |v i| ≤ 1 := hw _
  have hclose (i) (hi : i < H) : |y i - v (x+1+i)*z i| ≤ η/4 := by
    rw [hread,hrow]
    change |v (x+1+i)*sample m f g (x+1+i) - v (x+1+i)*z i| ≤ _
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv _)).trans (hz' _ hi)
  obtain ⟨T,hT,hm⟩ := detect (half_pos he) hq hv hper hz (weighted_close he hpos hs hclose)
  exact hclean T hT hm

end
end Liouville.Launch
