import Liouville.TowerScreened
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

theorem plan (A : M.Region D Y Pr p L ε) (h : C.Large p L)
    (hb : ∀ v, (bad v).card ≤ C.exclusions)
    (hs : Priming.Tests M.Z (fun x => L*x) L M.N C.b Pr D bad)
    (hr : Rates K τ C.d C.k T c a ξ β)
    (hu : Parameters Pr.card C.J C.d C.k C.H a C.exclusions u n)
    (X : State (screen D bad) P Γ) :
    Nonempty (Plan X Pr Y C.J β τ K) := by
  let F := C.bounds (A.screened bad) h X
  have hc : X.A.links ⊆ (Priming.clean (screen D bad) bad).links := by
    intro i hi
    have he := X.A.esub hi
    exact mem_filter.mpr ⟨he,(mem_filter.mp he).2⟩
  have hf : F.Screen C.exclusions :=
    ⟨M.h,M.z,M.N,C.b,M.Z,bad,hb,hs,hc,A.primes,(pow_pos A.window.positive _).trans_le h.2.1,
     C.lad.nonneg.trans (C.lad.mono (Nat.zero_le _)),M.project,
     Atlas.of_network M.sys (A.screened bad).paths M.poly,le_rfl,C.chart⟩
  exact F.plan C.size hu hf C.dp C.seed hr

theorem retain (hy : 0 < Y) (hp : 0 < Pr.card) (hd : 0 < δ)
    (hv : (D.vertices.card:ℝ) ≤ 2*Y)
    (hc : D.edges.card ≤ (screen D bad).edges.card + 2*D.vertices.card*Pr.card*C.exclusions)
    (he : δ*Y*(Pr.card:ℝ)^2 ≤ D.edges.card)
    (hn : 8*(C.exclusions:ℝ) ≤ δ*Pr.card) :
    δ/4 ≤ (screen D bad).full.density ((Pr.card:ℝ)^2) := by
  have hc' : (D.edges.card:ℝ) ≤ (screen D bad).edges.card +
      2*D.vertices.card*Pr.card*C.exclusions := by exact_mod_cast hc
  have h₁ : δ/2*Y*(Pr.card:ℝ)^2 ≤ (screen D bad).edges.card := by
    linarith only [he,hc',mul_le_mul_of_nonneg_right hv
      (by positivity : 0 ≤ (Pr.card:ℝ)*C.exclusions),
      mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (Y:ℝ)*Pr.card)]
  have hne : (screen D bad).edges.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((by positivity : (0:ℝ)<δ/2*Y*(Pr.card:ℝ)^2).trans_le h₁))
  obtain ⟨i,hi⟩ := hne
  have hz : 0 < (screen D bad).full.verts.card :=
    card_pos.mpr ⟨_,((screen D bad).inside i hi).1⟩
  unfold Part.density
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ h₁
  change δ/4*(D.vertices.card*(Pr.card:ℝ)^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ δ*(Pr.card:ℝ)^2)]
end Constants
end Model
end
end Liouville.Tower
