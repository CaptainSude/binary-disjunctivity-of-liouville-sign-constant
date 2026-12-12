import Liouville.StrongClosureWindow
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

open Replicate ClusterPack
open scoped Classical
variable {I : Type} {D : Network ℝ I G} {U : State D P Γ}
  {Pr : Finset ℕ} {k K H Y₀ : ℕ} {R' C B₀ : ℝ}
  {A T : Point → Point → Prop} {x y z : Point}

def AroundChart (coord : G → Fin d → ℝ) (B₀ B₁ B : ℝ) :=
  ∀ a b c, box coord B₀ a → box coord B₀ b → box coord B₁ c →
    box coord B (a⁻¹ * c * b)

theorem aroundBounds (geo : Window U.A.verts Pr R' Y₀)
    (mem : ∀ i ∈ U.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : Narrow U C) (hl : 0 < L) (hb : 0 ≤ B₀) (hc : 6*C ≤ H*R')
    (net : ∀ i ∈ (both U.A).links, OnWindows coord N B₀ R' L
      ((oriented D).src i*L/(oriented D).q i) ((oriented D).dst i*L/(oriented D).p i)
      ((oriented D).left i))
    (a : Atlas U coord N) (chart : AroundChart coord (enlarged B₀ (2*(2+H)) N)
      (enlarged B₀ (2*(2*(2+H)+H)) N) B) :
    AroundBounds U Pr coord N B₀ B R' L C := by
  intro i hi j hj par r hr s hs hd V hv
  obtain ⟨hp,hq⟩ := both_primes mem i hi
  obtain ⟨hp₁,hp₂⟩ := geo.band _ hp
  obtain ⟨hq₁,hq₂⟩ := geo.band _ hq
  obtain ⟨hr₁,hr₂⟩ := geo.band _ hr
  obtain ⟨hs₁,hs₂⟩ := geo.band _ hs
  obtain ⟨hd₁,he⟩ := oriented_edge hn i hi
  have hd₂ := (oriented_edge hn j hj).1
  have hF := net j hj
  rw [← par.1,← par.2] at hd₂ hF
  have hg : (((oriented D).p i:ℝ)+r+s) ≤ 6*((oriented D).q i:ℝ) := by
    linarith only [hr₂,hs₂,hp₂,hq₁]
  have hsum : (oriented D).p i+r+s ≤ 6*(oriented D).q i := by exact_mod_cast hg
  have h₀ : near (H*R') ((oriented D).dst i,r) ((oriented D).dst j,s) :=
    (around_displacement he.2.1 hsum hd₁ hd₂ hd).trans hc
  constructor
  · have hE := a.error ((both U.A).endpoints i hi).1 ((both U.A).endpoints i hi).2 he
    have hF' := a.error ((both U.A).endpoints j hj).1 ((both U.A).endpoints j hj).2
      (oriented_edge hn j hj).2
    have hV := a.error ((both U.A).endpoints i hi).1 ((both U.A).endpoints j hj).1 hv.2
    have h₁ := he.1
    have h₂ := he.2.1
    have h₃ : 0 < r := hv.2.1
    have h₄ : 0 < s := hv.2.2.1
    exact a.poly _ (a.sys.closed _ (P.mul_mem (P.mul_mem
      (P.inv_mem (a.sys.closed _ hE (s:ℝ) (by positivity)))
      (a.sys.closed _ hV ((oriented D).q i:ℝ) (by positivity)))
      (a.sys.closed _ hF' (r:ℝ) (by positivity))) ((oriented D).p i:ℝ)⁻¹ (by positivity))
  intro t ht
  obtain ⟨ha,hb'⟩ := both_slopes geo hl (x:=((oriented D).dst i,r)) (y:=((oriented D).dst j,s))
    (mem_product.mpr ⟨((both U.A).endpoints i hi).2,hr⟩)
    (mem_product.mpr ⟨((both U.A).endpoints j hj).2,hs⟩) h₀ ht
  have hw : (0:ℝ) ≤ 2+H := by positivity
  have hE' := scaled_arg geo.positive hp₁ hl hw ha hb (net i hi).symm
  have hF' := scaled_arg geo.positive hp₁ hl hw hb' hb hF.symm
  have hdn : |((oriented D).p i:ℝ)*(oriented D).src i -
      (oriented D).q i*(oriented D).dst i| ≤ H*R' :=
    hd₁.trans (by linarith [(abs_nonneg _).trans hd₁])
  have haux : |((oriented D).p i:ℝ)*((s:ℝ)*t/(oriented D).p i) -
      (oriented D).dst i*L| ≤ (2+H)*L := by
    rw [mul_div_cancel₀ _ (geo.positive.trans_le hp₁).ne']
    exact ha
  have hv' := shift_slope geo.positive hp₁ hq₂ hl hw haux hdn
  rw [show ((oriented D).q i:ℝ)*(s*t/(oriented D).p i) =
      (s:ℝ)*((oriented D).q i*((oriented D).p i:ℝ)⁻¹*t) by rw [div_eq_mul_inv]; ring] at hv'
  have hV' := scaled_arg geo.positive hs₁ hl (by positivity) hv' hb hv.1
  rw [mul_inv_cancel₀ (geo.positive.trans_le hs₁).ne',one_mul] at hV'
  have hout := chart _ _ _ hE' hF' hV'
  rw [mul_assoc (s:ℝ),mul_assoc (r:ℝ),mul_assoc ((oriented D).q i:ℝ)] at hout
  exact hout
end
end Liouville.Tower.Closure
