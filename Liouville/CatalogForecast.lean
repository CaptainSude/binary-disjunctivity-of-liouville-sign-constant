import Liouville.CatalogGrids
namespace Liouville.Interval
open Windows Filter Residues OrbitPredictor
noncomputable section
variable {k d : ℕ} {X : ℕ → ℕ} {Q : Marks} {O : OrbitClass} {a b : ℝ}
    {hx : Tendsto X atTop atTop} {ha : 0 < a} {hu : 8*a < 1} {hab : 9*a ≤ b}
    {F : ForecastRows k X Q O b} {S : SeedLimits ((F.orbit hx ha hu hab).predictor hx)}

structure Compatible (D : Catalog) (O : OrbitClass) (d : ℕ) : Prop where
  products : D.Products
  seed : ∃ c, O.family ⊆ (D.O c).family
  positive : 0 < d
  inverse : D.Inverse d
  direct : ∀ c, SmoothClass d (D.O c)

def forecastSchedule (D : Catalog) (S : SeedLimits ((F.orbit hx ha hu hab).predictor hx)) :
    Schedule a (X ∘ S.φ) := catalogSchedule D (hx.comp S.mono.tendsto_atTop) ha hab

theorem Compatible.align {D : Catalog} (h : Compatible D O d)
    (S : SeedLimits ((F.orbit hx ha hu hab).predictor hx)) :
    Aligned (S := S) (forecastSchedule D S) := by
  have hy := hx.comp S.mono.tendsto_atTop
  refine ⟨h.products,?_,fun i j hij n => nested a b hij _,?_⟩
  · obtain ⟨c,hc⟩ := h.seed
    have hb : Tendsto (fun n => blockLen b (X (S.φ n))) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((radius_grows (by linarith : 0 < b)).comp hy)
    refine ⟨c,?_⟩
    filter_upwards [S.mono.tendsto_atTop.eventually F.tiles,
      hb.eventually (eventually_ge_atTop 1)] with n hn hl
    change (D.O c).onTiles (width a b 0 (X (S.φ n))) (F.g (S.φ n))
    change 1 ≤ blockLen b (X (S.φ n)) at hl
    rw [width,pow_zero,mul_one,positiveLen,max_eq_right hl]
    intro q
    obtain ⟨v,hv,he⟩ := hn q
    exact ⟨v,hc hv,he⟩
  intro i
  filter_upwards [((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp
    hy).eventually (eventually_ge_atTop 1)] with n hn
  exact fun p => fits_prime ha hn b i p

theorem Compatible.lift {D : Catalog} (h : Compatible D O d)
    (hG : GridLaw (forecastSchedule D S) d) :
    LiftLaw (S := S) (forecastSchedule D S) :=
  ⟨h.align S,d,h.positive,h.inverse,h.direct,hG⟩

end
end Liouville.Interval
