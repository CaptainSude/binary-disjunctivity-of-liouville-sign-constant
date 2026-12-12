import Liouville.TowerScreenPlan
import Liouville.TowerScenario
namespace Liouville.Tower
open Closure
open Finset Replicate ClusterPack
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {X : State D P Γ} {Pr : Finset ℕ}
  {p L ρ K β τ : ℝ} {J Y k l H N w d u n a B : ℕ}
  {coord : G → Fin w → ℝ}
variable {h z e b T c : ℕ} {ξ ε y : ℝ}
namespace Model
variable {M : Model P Γ} {T c : ℕ} {δ μ : ℝ}
namespace Constants
variable (C : M.Constants ε K τ) {bad : ℝ → Finset ℕ}

variable {r : ℕ}
def Enough (C : M.Constants ε K τ) (c r : ℕ) :=
  ∀ T W : ℕ, 0 < T → c*T^r ≤ W →
    ∃ (a u n : ℕ) (ξ β : ℝ), Rates K τ C.d C.k T c a ξ β ∧
      Parameters W C.J C.d C.k C.H a C.exclusions u n

theorem enough (hk : 0 < K) (ht : 0 < τ) : ∃ c r : ℕ, 0 < c ∧ C.Enough c r :=
  choices hk ht C.J C.d C.k C.H C.exclusions

theorem build (A : M.Region D Y Pr p L ε) (h : C.Large p L) (hx : C.Regular D L)
    (hk : 0 < K) (ht : 0 < τ) (hK : τ ≤ K) (hd : 0 < δ)
    (h₁ : τ ≤ δ/4) (h₂ : 2*K*τ ≤ δ^2/64)
    (hy : 0 < Y) (hp : 0 < Pr.card) (hL : 0 < b) (hl : ∀ r ∈ Pr, b ≤ r)
    (hT : 0 < T) (hh : C.Enough c r) (hw : c*T^r ≤ Pr.card)
    (he : δ*Y*(Pr.card:ℝ)^2 ≤ D.edges.card)
    (hn : 8*(C.exclusions:ℝ) ≤ δ*Pr.card)
    (hg : Growth D Y ((Pr.card:ℝ)^2) K τ ρ)
    (hρ : ρ ≤ (Y:ℝ)*(Pr.card:ℝ)^2/((c:ℝ)*T)) :
    ∃ (bad : ℝ → Finset ℕ) (S : Scenario (screen D bad) P Γ),
      S.Pr = Pr ∧ S.p = p ∧ S.Y = Y ∧ S.T = T ∧ S.L = b ∧ S.τ = τ ∧ S.K = K := by
  obtain ⟨bad,hb,hc,hs⟩ := C.screen_exists A h hx
  have hr := C.retain hy hp hd hg.size hc he hn
  obtain ⟨a,u,n,ξ,β,hu,hv⟩ := hh T _ hT hw
  have hi : 2*(δ^2/64)*(screen D bad).full.mass Y ≤
      (screen D bad).full.density ((Pr.card:ℝ)^2)^2 := by
    have hm : (screen D bad).full.mass Y ≤ 2 :=
      (div_le_iff₀ (by positivity : 0 < (Y:ℝ))).mpr hg.size
    linarith only [pow_le_pow_left₀ (by positivity) hr 2,
      mul_le_mul_of_nonneg_left hm (sq_nonneg δ)]
  exact ⟨bad,⟨M.sys,Pr,p,Y,b,T,C.J,K,τ,ρ,β,ξ,δ^2/64,(A.screened bad).edges,A.window,
    (A.screened bad).narrow,subset_growth hg bad,⟨hy,hp,hL,hT,C.jp⟩,
    ⟨hk,by positivity,ht,hu.bp,hu.xp⟩,hl,hu.loss,h₂,hK,C.frontier,hu.thin,
    hu.remainder (by positivity) (by positivity) hρ,h₁.trans hr,hi,
    fun X _ => C.plan A h hb hs hu hv X⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Constants
end Model
end
end Liouville.Tower
