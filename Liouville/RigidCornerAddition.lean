import Liouville.RigidCornerSupply

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

open Closure
variable {x y t v : ℝ} {s q : ℕ} {E F U : ℝ → G} {a e f : Point}

namespace Layer
variable {R : Layer Γ h z}

/-- Only the restriction of the vertical group law to the kernel is needed. -/
structure Addition (R : Layer Γ h z) : Prop where
  hor : ∀ x y i, R.hor (x*y) i = R.hor x i + R.hor y i
  ver : ∀ x y, (∀ i, R.hor y i = 0) → ∀ j, R.ver (x*y) j = R.ver x j + R.ver y j

theorem Addition.central (ha : R.Addition) {g : G}
    (hg : ∀ i, R.hor g i = 0) : g ∈ Subgroup.center G := by
  have hone (i : Fin h) : R.hor 1 i = ((0 : Fin h → ℤ) i : ℝ) := by
    have h := ha.hor 1 1 i
    simp only [one_mul] at h
    simp only [Pi.zero_apply,Int.cast_zero]
    linarith
  have hz (i : Fin h) : R.hor g i = ((0 : Fin h → ℤ) i : ℝ) := by simp [hg]
  apply Subgroup.mem_center_iff.mpr
  intro y
  have he : y⁻¹*g*y = g := by
    apply R.separate _ _ (R.conjugate_h _ _)
    funext j
    rw [R.conjugate_v g y _ hz j]
    have hc := R.conjugate_v 1 y _ hone j
    rw [mul_one,inv_mul_cancel] at hc
    linarith
  calc
    _ = y*(y⁻¹*g*y) := by rw [he]
    _ = _ := by group

theorem Addition.difference (ha : R.Addition) {x y : G} (hx : R.hor x = R.hor y) :
    y⁻¹*x ∈ Subgroup.center G ∧
    ∀ i, R.coordinates (y⁻¹*x) i = R.coordinates x i - R.coordinates y i := by
  have hh (i) : R.hor (y⁻¹*x) i = 0 := by
    have hu := ha.hor y (y⁻¹*x) i
    rw [mul_inv_cancel_left,hx] at hu
    linarith
  refine ⟨ha.central hh,?_⟩
  intro i
  refine Fin.addCases (m:=h) (n:=z) (fun j => ?_) (fun j => ?_) i
  · simp only [coordinates,Fin.append_left,hh,hx,sub_self]
  simp only [coordinates,Fin.append_right]
  have hv := ha.ver y (y⁻¹*x) hh j
  rw [mul_inv_cancel_left] at hv
  linarith

theorem integral {g : G} (hg : g ∈ Γ) : ∀ i, Integer (R.coordinates g i) := by
  intro i
  refine Fin.addCases (m:=h) (n:=z) (fun j => ?_) (fun j => ?_) i
  · simpa only [coordinates,Fin.append_left] using R.integral_h g hg j
  simpa only [coordinates,Fin.append_right] using R.integral_v g hg j
end Layer

end
end Liouville.Tower.Priming
