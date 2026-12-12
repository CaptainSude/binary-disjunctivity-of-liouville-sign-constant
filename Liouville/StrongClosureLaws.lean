import Liouville.StrongClosureRect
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

variable {B₁ B₂ : ℝ} {J u n m : ℕ}

structure Step (U : State D P Γ) (Pr : Finset ℕ) (coord : G → Fin d → ℝ) (N : ℕ)
    (ρ R' L : ℝ) (H k : ℕ) (A T : Point → Point → Prop) where
  C : ℝ
  B₀ : ℝ
  B₁ : ℝ
  B₂ : ℝ
  narrow : Narrow U C
  width : 6*C ≤ H*R'
  around : AroundBounds U Pr coord N B₀ B₁ R' L C
  via : ViaBounds U Pr coord N B₁ B₂ R' L (6*C)
  first : Ready U Pr coord N ρ B₁ R' L k
  second : Ready U Pr coord N ρ B₂ R' L k
  before : ∀ x y, A x y → rel U Pr coord N B₀ R' L C x y
  after : ∀ x y, rel U Pr coord N B₂ R' L (2*(6*C)) x y → T x y

def laws (A : Schedule U Pr J u n m)
    (geo : Window U.A.verts Pr R' Y₀)
    (src : SrcUnique U.A) (dst : Unique U.A)
    (mem : ∀ i ∈ U.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (diag : ∀ j ≤ 2*J, ∀ z ∈ U.A.verts ×ˢ Pr, A.S j z z)
    (size : k*(2*H+1) < K)
    (step : ∀ j ≤ 2*J, Step U Pr coord N ρ R' L H k (A.S j) (A.R (j+1))) :
    Schedule.Laws A (2*H+1) K where
  T j := if hj : j ≤ 2*J then
      rel U Pr coord N (step j hj).B₁ R' L (6*(step j hj).C)
    else fun _ _ => False
  dist j := if hj : j ≤ 2*J then near (6*(step j hj).C) else fun _ _ => False
  src := src
  dst := dst
  mem := mem
  diag := diag
  sep := by
    intro j hj y _ a _ b hb
    simp only [dif_pos hj]
    exact separated geo (step j hj).width hb
  disp := by
    intro j hj z _ w _ p _ hr
    simp only [dif_pos hj]
    let o := step j hj
    obtain ⟨_,_,_,_,_,_,hl,h₁,h₂,h₃,he,_⟩ :=
      extract_rect geo mem o.narrow o.around o.before hr
    exact around_displacement he.2.1 hl h₁ h₂ h₃
  rect := by
    intro j hj z hz w hw F hF hs hr
    simp only [dif_pos hj]
    let o := step j hj
    have hk : k ≤ k*(2*H+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact restricted_rect geo mem o.narrow o.around o.before o.first hz hw hF
      ((hk.trans_lt size).trans hs) hr
  chain := by
    intro j hj
    simp only [dif_pos hj]
    intro x y F hF he
    let o := step j hj
    exact o.after _ _ (restricted_close geo o.second o.width size o.via x y F hF he)

end
end Liouville.Tower.Closure
