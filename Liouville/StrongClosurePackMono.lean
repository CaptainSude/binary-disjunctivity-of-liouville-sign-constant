import Liouville.StrongClosurePack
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
variable {C' B₁ B₂ B₃ u v : ℝ}

omit [Group G] in
theorem OnWindows.mono (h : OnWindows coord N B₀ R' L u v E) (hb : B₀ ≤ B₁) :
    OnWindows coord N B₁ R' L u v E :=
  ⟨h.1, fun t ht i => (h.2 t ht i).trans hb⟩

theorem rel_mono (hb : B₀ ≤ B₁) (hc : C ≤ C') {x y : Point}
    (h : rel U Pr coord N B₀ R' L C x y) : rel U Pr coord N B₁ R' L C' x y := by
  obtain ⟨hx,hy,hd,E,he,hg⟩ := h
  exact ⟨hx,hy,hd.trans hc,E,he.mono hb,hg⟩

theorem ViaBounds.shrink (h : ViaBounds U Pr coord N B₀ B₁ R' L C') (hc : C ≤ C') :
    ViaBounds U Pr coord N B₀ B₁ R' L C :=
  fun x hx y hy z hz h₁ h₂ =>
    h x hx y hy z hz (le_trans h₁ hc) (le_trans h₂ hc)

theorem AroundBounds.shrink (h : AroundBounds U Pr coord N B₀ B₁ R' L C') (hc : C ≤ C') :
    AroundBounds U Pr coord N B₀ B₁ R' L C :=
  fun i hi j hj hp r hr s hs h₁ =>
    h i hi j hj hp r hr s hs (le_trans h₁ hc)

theorem Narrow.mono (h : Narrow U C) (hc : C ≤ C') : Narrow U C' :=
  fun i hi => (h i hi).trans hc

theorem Arrow.mono (h : Arrow U coord N B₀ R' L x y E) (hb : B₀ ≤ B₁) :
    Arrow U coord N B₁ R' L x y E :=
  ⟨h.1.mono hb,h.2⟩

theorem ViaBounds.mono (h : ViaBounds U Pr coord N B₁ B₂ R' L C') (hb : B₀ ≤ B₁)
    (hb' : B₂ ≤ B₃) (hc : C ≤ C') : ViaBounds U Pr coord N B₀ B₃ R' L C := by
  intro x hx y hy z hz h₁ h₂ E F he hf
  exact (h.shrink hc x hx y hy z hz h₁ h₂ E F (he.mono hb)
    (hf.imp (fun h => h.mono hb) (fun h => h.mono hb))).mono hb'

theorem AroundBounds.mono (h : AroundBounds U Pr coord N B₁ B₂ R' L C') (hb : B₀ ≤ B₁)
    (hb' : B₂ ≤ B₃) (hc : C ≤ C') : AroundBounds U Pr coord N B₀ B₃ R' L C := by
  intro i hi j hj hp r hr s hs h₁ E he
  exact (h.shrink hc i hi j hj hp r hr s hs h₁ E (he.mono hb)).mono hb'
end
end Liouville.Tower.Closure
