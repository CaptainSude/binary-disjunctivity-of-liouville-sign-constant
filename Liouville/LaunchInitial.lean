import Liouville.LaunchStageBuild
import Liouville.LaunchAssemble
import Liouville.LaunchGuard
import Liouville.LaunchLimits
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ} {F : Set Row}
  {X H i q d j k : ℕ} {S Q : Finset ℕ} {p η δ : ℝ}

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY MalcevModel.group
variable {B : OrbitCharts} {m : MalcevModel B} {f : B.Y → ℝ} {K ε α : ℝ} {L : Finset (Test d)}

open Residues.Cyclic

theorem Scheme.initial (A : Scheme M F d q η) (pnt : PrimeAsymptotics)
    (hd : 0 < d) (hq : 0 < q) (hl : Lower d) (U : Scales) (he : 0 < η) (hδ : 0 < δ) :
    ∃ T : ℕ → Test d, ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many U F η δ (φ n) (S n)) → Clean T U φ S →
      Spectrum.Ready F U φ S η → Initial U φ := by
  obtain ⟨T,hT⟩ := guarding hd A.tests U
  refine ⟨T,?_⟩
  intro φ S ht hm hc hr
  obtain ⟨a,p,Q,_,_,hs,hb⟩ := hr (1/10) (by norm_num) (by norm_num)
  obtain ⟨ε,k,N,L,hep,hk,hsift⟩ := A.sift
  obtain ⟨_,hy,hy'⟩ := sizes (U:=U) ht
  have hb' := hb _ (show ∀ᶠ i in atTop, 1 ≤ (height (U.X (φ i)) (U.H (φ i)):ℝ) ∧
      (height (U.X (φ i)) (U.H (φ i)):ℝ) ≤ U.X (φ i) by
    filter_upwards [hy.eventually (eventually_ge_atTop 1),hy'] with i hi he'
    exact ⟨hi,he'.1⟩)
  have hlim := limits pnt ht hl hs hb' he hδ hq k N L
  have hfrac : 0 < fraction (η*δ/q) k := by unfold fraction; positivity
  refine assemble ht he hq hep hfrac A.C A.shape (hT φ S ht hc) hy hb' ?_
  filter_upwards [hlim,hs] with i hi hsel
  obtain ⟨h₁,h₂,h₃,h₄,hbig,hp,hu,hsize,hN,hn,ho⟩ := hi
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  obtain ⟨_,_,_,D,hx,hh,hq',hf⟩ := hsel
  have hm' := (hm i).2.1
  rw [← hx,← hh] at hm'
  simp only [← hx,← hh,← hq'] at hbig hp hu hsize hN hn ho ⊢
  exact stage A D hδ hq hm' hf hbig hp hu hsize hN hk hn ho hsift

end
end Liouville.Launch
