import Liouville.TileJetBounds

namespace Liouville.Tile
open Finset Collision
noncomputable section
variable {b : ℕ} {J : Fin b → Fin b → ℤ} {M A B H : ℝ} {a d : Vec b}

theorem rot_bound (hJ : ∀ i j, |(J i j:ℝ)| ≤ M) (hH : 1 ≤ H) (X Y : Jet b)
    (ha : ∀ j, |X.a j| ≤ H) (hd : ∀ j, |X.d j| ≤ H)
    (h₁ : ∀ j, |Y.a j-X.a j| ≤ 1/H) (h₂ : ∀ j, |Y.d j-X.d j| ≤ 1/H)
    (h₃ : |Y.z-X.z| ≤ 1/H) :
    |rot J Y.a Y.d Y.z (corner X.a) - rot J X.a X.d X.z (corner X.a)| ≤
      1 + 4*((b:ℝ)^2*M) := by
  have hp : 0 < H := by linarith
  have hs : 1/H ≤ 1 := div_le_self zero_le_one hH
  have hv (j) : |Y.d j| ≤ 2*H := by
    have he := abs_add_le (Y.d j-X.d j) (X.d j)
    rw [sub_add_cancel] at he
    exact he.trans (by linarith only [hd j,h₂ j,hH,hs])
  have h₄ (j) : |X.a j| ≤ 2*H := (ha j).trans (by linarith)
  have hA := bracket_bound (a:=Y.a-X.a) hJ h₁ hv
  have hB := bracket_bound (d:=Y.d-X.d) hJ h₄ h₂
  have hC := bracket_bound (d:=Y.d-X.d) hJ (corner_bound hH ha) h₂
  rw [show 1/H*(2*H) = 2 by field_simp] at hA
  rw [show 2*H*(1/H) = 2 by field_simp] at hB hC
  rw [rot_delta,abs_le]
  obtain ⟨hA₁,hA₂⟩ := abs_le.mp hA
  obtain ⟨hB₁,hB₂⟩ := abs_le.mp hB
  obtain ⟨hC₁,hC₂⟩ := abs_le.mp hC
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp (h₃.trans hs)
  constructor <;> linarith only [hA₁,hA₂,hB₁,hB₂,hC₁,hC₂,hz₁,hz₂]

theorem variation (J : Fin b → Fin b → ℤ) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ i j, |(J i j:ℝ)| ≤ K) ∧
      ∀ H : ℝ, 1 ≤ H → ∀ X Y : Jet b, (∀ j, |X.a j| ≤ H) → (∀ j, |X.d j| ≤ H) →
      (∀ j, |Y.a j-X.a j| ≤ 1/H) → (∀ j, |Y.d j-X.d j| ≤ 1/H) → |Y.z-X.z| ≤ 1/H →
      Good J K Y.a Y.d Y.z (corner X.a) (color X.d (rot J X.a X.d X.z (corner X.a))) := by
  obtain ⟨M,hm,hJ⟩ := matrix_bound J
  have ht : 0 ≤ (b:ℝ)^2*M := by positivity
  refine ⟨2 + 4*((b:ℝ)^2*M) + M,by linarith,fun i j => (hJ i j).trans (by linarith),?_⟩
  intro H hH X Y ha hd h₁ h₂ h₃
  have hs : 1/H ≤ 1 := div_le_self zero_le_one hH
  have he (x y : ℝ) (h : |y-x| ≤ 1/H) :
      |y-⌊x⌋| ≤ 2 + 4*((b:ℝ)^2*M) + M :=
    (abs_sub_le y x _).trans (by linarith only [h,hs,floor_near x,ht,hm])
  refine ⟨fun j => ?_,fun j => ?_,?_⟩
  · simp only [Pi.add_apply,liftZ,corner,Int.cast_neg,← sub_eq_add_neg]
    exact he _ _ (h₁ j)
  · simp only [Pi.sub_apply,tail,color,Fin.cons_succ]
    exact he _ _ (h₂ j)
  simp only [head,color,Fin.cons_zero]
  have h := rot_bound hJ hH X Y ha hd h₁ h₂ h₃
  exact (abs_sub_le _ (rot J X.a X.d X.z (corner X.a)) _).trans
    ((add_le_add h (floor_near _)).trans (by linarith only [hm]))

end
end Liouville.Tile
