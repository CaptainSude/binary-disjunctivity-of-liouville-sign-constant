import Liouville.MellinPrefix
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

open Sieve Sliding Filter

theorem reduction (hp : PrimeInput) (hl : LongInput) : Truncated := by
  intro A q D hq χ a ε u ha hu' he hu
  obtain ⟨C,hc,hp'⟩ := hp q hq χ
  let B := 8*C^2*cost^2+50
  have hb : 0 < B := by unfold B; positivity
  let δ := Real.sqrt (ε/B)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : B*δ^2 = ε := by
    rw [show δ^2 = ε/B from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hb.ne']
  filter_upwards [hp' A (D+4) a δ ha hu' hd,A.large.eventually (hl q hq χ (D+4) δ hd),
    (tendsto_natCast_atTop_atTop.comp A.large).eventually (eventually_ge_atTop (1+spacing)),
    A.eventually_le,A.large.eventually (eventually_gt_atTop 0)] with i h₁ h₂ hx hh hx'
  intro Q hQ j hj v hv S hs
  have h₃ := band_size hQ hj
  have hj' : 2^j ≤ A.H i := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans h₃
  rw [← heq]
  exact combined χ v Q hx' hh hu (by positivity) hj' hc S
    (fun k hk => h₁ Q hQ j hj _ (freq hx hv (hs k hk)))
    (fun k hk => h₂ _ (by positivity) (h₃.trans hh) _ (freq hx hv (hs k hk)))

end
end Liouville.Mellin
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision

theorem disjunctive_of_mellin_catalogs (odd : OddInput) (hψ : Explicit.PsiEstimate)
    (hp : Mellin.PrimeInput) (hl : Mellin.PrefixInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LatticeSieveCatalogs (ChartClass eligible)) :
    Disjunctive number :=
  disjunctive_of_energy_catalogs odd hψ (Mellin.reduction hp hl.long).spectral.energy inputs

end Liouville
