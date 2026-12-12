import Liouville.StrongClosurePaths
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

def Narrow (U : State D P Γ) (C : ℝ) :=
  ∀ i ∈ U.A.links, |(D.p i:ℝ)*D.src i-D.q i*D.dst i| ≤ C

theorem oriented_edge (h : Narrow U C) (i : I × Bool) (hi : i ∈ (both U.A).links) :
    |((oriented D).p i:ℝ)*(oriented D).src i-(oriented D).q i*(oriented D).dst i| ≤ C ∧
    Edge P Γ U.M ((oriented D).p i) ((oriented D).q i) ((oriented D).left i)
      (U.current ((oriented D).src i)) (U.current ((oriented D).dst i)) := by
  obtain ⟨i,b⟩ := i
  have he := U.good i (mem_both.mp hi)
  have hn := h i (mem_both.mp hi)
  cases b
  · exact ⟨hn,he⟩
  rw [abs_sub_comm] at hn
  exact ⟨hn,flipEdge he⟩

def AroundBounds (U : State D P Γ) (Pr : Finset ℕ) (coord : G → Fin d → ℝ) (N : ℕ)
    (B₀ B R' L C : ℝ) :=
  ∀ i ∈ (both U.A).links, ∀ j ∈ (both U.A).links, parallel (oriented D) i j →
  ∀ r ∈ Pr, ∀ s ∈ Pr,
    near C ((oriented D).src i,r) ((oriented D).src j,s) → ∀ E,
    Arrow U coord N B₀ R' L ((oriented D).src i,r) ((oriented D).src j,s) E →
    OnWindows coord N B R' L ((oriented D).dst i*L/s) ((oriented D).dst j*L/r)
      (around ((oriented D).p i) ((oriented D).q i) r s
        ((oriented D).left i) ((oriented D).left j) E)

theorem extract_rect (geo : Window U.A.verts Pr R' Y₀)
    (mem : ∀ i ∈ U.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : Narrow U C) (hw : AroundBounds U Pr coord N B₀ B R' L C)
    (hs : ∀ x y, A x y → rel U Pr coord N B₀ R' L C x y)
    (hr : Replicate.rectangle (both U.A) A y z p) :
    ∃ (q : ℕ) (x w : ℝ) (E F V : ℝ → G), p+y.2+z.2 ≤ 6*q ∧
      |p*x-q*y.1| ≤ C ∧ |p*w-q*z.1| ≤ C ∧ |y.2*x-z.2*w| ≤ C ∧
      Edge P Γ U.M p q E (U.current x) (U.current y.1) ∧
      Edge P Γ U.M p q F (U.current w) (U.current z.1) ∧
      Edge P Γ U.M y.2 z.2 V (U.current x) (U.current w) ∧
      OnWindows coord N B R' L (y.1*L/z.2) (z.1*L/y.2) (around p q y.2 z.2 E F V) := by
  obtain ⟨i,hi,j,hj,rfl,par,iy,jz,ha⟩ := hr
  obtain ⟨hx,hw',hd,E,hb,he⟩ := hs _ _ ha
  have hyr := (mem_product.mp hx).2
  have hzs := (mem_product.mp hw').2
  have ht := hw i hi j hj par _ hyr _ hzs hd E ⟨hb,he⟩
  obtain ⟨hd₁,he₁⟩ := oriented_edge hn i hi
  obtain ⟨hd₂,he₂⟩ := oriented_edge hn j hj
  rw [← par.1,← par.2] at hd₂ he₂
  rw [← iy,← jz]
  refine ⟨_,_,_,_,_,E,?_,hd₁,hd₂,hd,he₁,he₂,he,ht⟩
  obtain ⟨hp,hq⟩ := both_primes mem i hi
  have hr := (geo.band y.2 hyr).2
  have hs' := (geo.band z.2 hzs).2
  have hg : (((oriented D).p i:ℝ)+y.2+z.2) ≤ 6*((oriented D).q i:ℝ) := by
    linarith only [hr,hs',(geo.band _ hp).2,(geo.band _ hq).1]
  exact_mod_cast hg

theorem restricted_rect (geo : Window U.A.verts Pr R' Y₀)
    (mem : ∀ i ∈ U.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : Narrow U C) (hw : AroundBounds U Pr coord N B₀ B R' L C)
    (hs : ∀ x y, A x y → rel U Pr coord N B₀ R' L C x y)
    (rd : Ready U Pr coord N ρ B R' L k)
    (hy : y ∈ U.A.verts ×ˢ Pr) (hz : z ∈ U.A.verts ×ˢ Pr)
    {J : Finset ℕ} (sub : J ⊆ Pr) (size : k < J.card)
    (hr : ∀ p ∈ J, Replicate.rectangle (both U.A) A y z p) :
    rel U Pr coord N B R' L (6*C) y z := by
  refine ⟨hy,hz,(rd _ sub size).rectangle ?_⟩
  intro p hp
  obtain ⟨q,x,w,E,F,V,h⟩ := extract_rect geo mem hn hw hs (hr p hp)
  exact ⟨q,x,w,_,_,E,F,V,h⟩

end
end Liouville.Tower.Closure
