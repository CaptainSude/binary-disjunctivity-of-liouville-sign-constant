import Liouville.DirichletScale
namespace Liouville.DirichletBounds
open Finset Filter Topology Spectrum Characters ArithmeticFunction Explicit
noncomputable section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

open Sliding Sieve
def AllPsi := ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, PsiBound χ

theorem AllPsi.primes (ht : AllPsi) (h : PsiEstimate) : Mellin.PrimeInput := by
  intro q hq χ
  refine ⟨64,by norm_num,?_⟩
  intro A D a δ ha _ hd
  obtain ⟨r,hr⟩ := eventually_atTop.1 (saving_theta χ (ht q hq χ))
  obtain ⟨b,hb⟩ := eventually_atTop.1 (plentiful h)
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop
    (by norm_num : (0:ℝ)<1/8)).eventually (gt_mem_nhds (show 0 < δ/64 by positivity)))
  have hh := (tendsto_rpow_atTop (half_pos ha)).comp
    (tendsto_natCast_atTop_atTop.comp A.long)
  have hx := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp A.large
  have hl := Real.tendsto_log_atTop.comp hx
  filter_upwards [hh.eventually (eventually_ge_atTop 2),hh.eventually (eventually_ge_atTop r),
    hh.eventually (eventually_ge_atTop b),hh.eventually (eventually_ge_atTop s),
    A.long.eventually (eventually_gt_atTop 0),hx.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (Real.log (2+1)+(D:ℝ))),
    log_room A (half_pos ha) (2*32)] with i h₂ h₃ h₄ h₅ hi hx' hl' hd' hg
  intro Q hQ j hj w hw
  obtain ⟨hp,hf⟩ := band_lower hi h₂ hQ hj
  apply normalized χ (h₂.trans hp) hf (hb _ (h₄.trans hp) _ hf) (hs _ (h₅.trans hp)).le
  intro x hxl _
  apply hr _ ((h₃.trans hp).trans hxl)
  exact (Explicit.freq zero_lt_one hx' hd' hl' (by simpa using hw :
    |w| ≤ 1*(A.X i:ℝ)^D)).trans (hg.trans (hp.trans hxl))
end
end Liouville.DirichletBounds

namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision

theorem disjunctive_of_dirichlet_catalogs (odd : OddInput) (hψ : Explicit.PsiEstimate)
    (hp : DirichletBounds.AllPsi) (hl : Mellin.PrefixInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LatticeSieveCatalogs (ChartClass eligible)) :
    Disjunctive number :=
  disjunctive_of_mellin_catalogs odd hψ (hp.primes hψ) hl inputs

end Liouville
