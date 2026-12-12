import Liouville.StrongClosureLaws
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

variable {W : ℝ} {u v : ℝ}

theorem narrow_slope (hr : 0 < R') (hp : R' ≤ (p:ℝ)) (hu : (p:ℝ) ≤ 2*R')
    (_hL : 0 < L) (ht : |t-u*L/p| ≤ L/(2*R')) :
    |p*t-u*L| ≤ L := by
  have hpos := hr.trans_le hp
  rw [← mul_div_cancel₀ (u*L) hpos.ne', ← mul_sub, abs_mul, abs_of_pos hpos]
  exact (mul_le_mul hu ht (abs_nonneg _) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem shift_slope (hr : 0 < R') (hp : R' ≤ (p:ℝ)) (hq : (q:ℝ) ≤ 2*R')
    (hL : 0 < L) (hw : 0 ≤ W) (ht : |p*t-v*L| ≤ W*L)
    (hd : |p*u-q*v| ≤ H*R') :
    |q*t-u*L| ≤ (2*W+H)*L := by
  apply le_of_mul_le_mul_left _ (hr.trans_le hp)

  have h₁ : |(q:ℝ)*(p*t-v*L)| ≤ 2*R'*(W*L) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hq ht (abs_nonneg _) (by positivity)
  have h₂ : |(p*u-q*v)*L| ≤ H*R'*L := by
    rw [abs_mul,abs_of_pos hL]
    exact mul_le_mul_of_nonneg_right hd hL.le
  have hb := mul_le_mul_of_nonneg_right hp (show 0 ≤ (2*W+H)*L by positivity)
  rw [← abs_of_pos (hr.trans_le hp),← abs_mul]
  rw [abs_of_pos (hr.trans_le hp)]
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith only [hb,h₃,h₆],by linarith only [hb,h₄,h₅]⟩

theorem both_slopes (geo : Window U.A.verts Pr R' Y₀) (hL : 0 < L)
    (hx : x ∈ U.A.verts ×ˢ Pr) (hy : y ∈ U.A.verts ×ˢ Pr) (hd : near (H*R') x y)
    (ht : |t-x.1*L/y.2| ≤ L/(2*R') ∨ |t-y.1*L/x.2| ≤ L/(2*R')) :
    |y.2*t-x.1*L| ≤ (2+H)*L ∧ |x.2*t-y.1*L| ≤ (2+H)*L := by
  obtain ⟨hp,hp'⟩ := geo.band _ (mem_product.mp hx).2
  obtain ⟨hq,hq'⟩ := geo.band _ (mem_product.mp hy).2
  have hu : L ≤ (2+H)*L := by nlinarith [(Nat.cast_nonneg (α:=ℝ) H)]
  rcases ht with ha|ha
  · have hs := narrow_slope geo.positive hq hq' hL ha
    unfold near at hd
    rw [abs_sub_comm] at hd

    refine ⟨?_,?_⟩
    · linarith
    simpa using shift_slope geo.positive hq hp' hL (by norm_num : (0:ℝ) ≤ 1)
      (u:=y.1) (v:=x.1) (t:=t) (by simpa using hs) hd
  have hs := narrow_slope geo.positive hp hp' hL ha
  refine ⟨?_,hs.trans hu⟩
  simpa using shift_slope geo.positive hp hq' hL (by norm_num : (0:ℝ) ≤ 1)
    (u:=x.1) (v:=y.1) (t:=t) (by simpa using hs) hd

end
end Liouville.Tower.Closure
