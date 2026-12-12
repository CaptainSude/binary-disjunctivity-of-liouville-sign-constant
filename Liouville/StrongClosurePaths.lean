import Liouville.StrongClosureRegion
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

def Arrow (U : State D P Γ) (coord : G → Fin d → ℝ) (N : ℕ)
    (B R' L : ℝ) (x y : Point) (E : ℝ → G) :=
  OnWindows coord N B R' L (x.1*L/y.2) (y.1*L/x.2) E ∧
  Edge P Γ U.M x.2 y.2 E (U.current x.1) (U.current y.1)

def ViaBounds (U : State D P Γ) (Pr : Finset ℕ) (coord : G → Fin d → ℝ) (N : ℕ)
    (B₀ B R' L C : ℝ) :=
  ∀ x ∈ U.A.verts ×ˢ Pr, ∀ y ∈ U.A.verts ×ˢ Pr, ∀ z ∈ U.A.verts ×ˢ Pr,
    near C x y → near C y z → ∀ E F, Arrow U coord N B₀ R' L x y E →
    (Arrow U coord N B₀ R' L y z F ∨ Arrow U coord N B₀ R' L z y F⁻¹) →
    OnWindows coord N B R' L (x.1*L/z.2) (z.1*L/x.2) (via x.2 y.2 z.2 E F)

theorem through_set (geo : Window U.A.verts Pr R' Y₀)
    (rd : Ready U Pr coord N ρ B R' L k) (bound : C ≤ H*R') (size : k*(2*H+1) < K)
    (hw : ViaBounds U Pr coord N B₀ B R' L C)
    (F : Finset Point) (hf : K ≤ F.card)
    (hl : ∀ y ∈ F, rel U Pr coord N B₀ R' L C x y)
    (hr : ∀ y ∈ F, rel U Pr coord N B₀ R' L C y z ∨ rel U Pr coord N B₀ R' L C z y) :
    rel U Pr coord N B R' L (2*C) x z := by
  have hs : F ⊆ U.A.verts ×ˢ Pr := fun y hy => (hl y hy).2.1
  have hm := spread geo bound hs (x:=x) (fun y hy => (hl y hy).2.2.1)
  have ha : k < (F.image Prod.snd).card := by
    by_contra! hc
    exact (not_lt_of_ge (hf.trans (hm.trans (Nat.mul_le_mul_right _ hc)))) size
  have sub : F.image Prod.snd ⊆ Pr := by
    intro q hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    exact (mem_product.mp (hs hy)).2
  obtain ⟨w,hf'⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (size.trans_le hf))
  have hx := (hl w hf').1
  have hz := (hr w hf').elim (fun h => h.2.1) (fun h => h.1)
  refine ⟨hx,hz,(rd _ sub ha).chain ?_⟩
  intro q hq
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  obtain ⟨_,hm,hl,E,hE,hx'⟩ := hl y hy
  rcases hr y hy with ⟨_,_,hr,F,hF,hz'⟩|⟨_,_,hr,F,hF,hz'⟩
  · exact ⟨y.1,_,E,F,hl,hr,hx',hz',hw _ hx _ hm _ hz hl hr E F ⟨hE,hx'⟩ (Or.inl ⟨hF,hz'⟩)⟩
  rw [abs_sub_comm] at hr
  exact ⟨y.1,_,E,F⁻¹,hl,hr,hx',flipEdge hz',hw _ hx _ hm _ hz hl hr E F⁻¹
    ⟨hE,hx'⟩ (Or.inr (by rw [inv_inv]; exact ⟨hF,hz'⟩))⟩

theorem restricted_closure (geo : Window U.A.verts Pr R' Y₀)
    (rd : Ready U Pr coord N ρ B R' L k) (bound : C ≤ H*R') (size : k*(2*H+1) < K)
    (hw : ViaBounds U Pr coord N B₀ B R' L C) :
    ClusterPack.Closure K (rel U Pr coord N B₀ R' L C) (rel U Pr coord N B R' L (2*C)) :=
  fun _ _ F hf he => through_set geo rd bound size hw F hf
    (fun y hy => (he y hy).1) (fun y hy => Or.inl (he y hy).2)

theorem restricted_close (geo : Window U.A.verts Pr R' Y₀)
    (rd : Ready U Pr coord N ρ B R' L k) (bound : C ≤ H*R') (size : k*(2*H+1) < K)
    (hw : ViaBounds U Pr coord N B₀ B R' L C) :
    Replicate.Close K (rel U Pr coord N B₀ R' L C) (rel U Pr coord N B R' L (2*C)) :=
  fun _ _ F hf he => through_set geo rd bound size hw F hf
    (fun y hy => (he y hy).1) (fun y hy => Or.inr (he y hy).2)

end
end Liouville.Tower.Closure
