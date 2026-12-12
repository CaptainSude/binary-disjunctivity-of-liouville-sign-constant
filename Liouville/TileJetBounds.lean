import Liouville.TileJet

namespace Liouville.Tile
open Finset Collision
noncomputable section
variable {b : ℕ} {J : Fin b → Fin b → ℤ} {M A B H : ℝ} {a d : Vec b}

theorem bracket_bound (hJ : ∀ i j, |(J i j:ℝ)| ≤ M) (ha : ∀ j, |a j| ≤ A)
    (hd : ∀ j, |d j| ≤ B) :
    |bracket J a d| ≤ (b:ℝ)^2*M*(A*B) := by
  have hv (i) : |form J d i| ≤ b*(M*B) :=
    pair_bound (u:=liftZ (J i)) (hJ i) hd
  exact (pair_bound ha hv).trans_eq (by ring)

theorem matrix_bound (J : Fin b → Fin b → ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j, |(J i j:ℝ)| ≤ M := by
  refine ⟨∑ i, ∑ j, |(J i j:ℝ)|,by positivity,fun i j => ?_⟩
  have hh : |(J i j:ℝ)| ≤ ∑ k, |(J i k:ℝ)| :=
    single_le_sum (f:=fun k => |(J i k:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j)
  exact hh.trans (single_le_sum (f:=fun i => ∑ j, |(J i j:ℝ)|)
    (fun _ _ => by positivity) (mem_univ i))

theorem floor_near (x : ℝ) : |x-⌊x⌋| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  linarith only [Int.lt_floor_add_one x]

theorem corner_bound (hH : 1 ≤ H) (ha : ∀ j, |a j| ≤ H) :
    ∀ j, |liftZ (corner a) j| ≤ 2*H := by
  intro j
  rw [liftZ,corner,Int.cast_neg,abs_neg]
  have ht := abs_sub (a j) (a j-⌊a j⌋)
  rw [sub_sub_cancel] at ht
  exact ht.trans (by linarith only [ha j,floor_near (a j),hH])

theorem bracket_delta (J : Fin b → Fin b → ℤ) (a d c e : Vec b) :
    bracket J a d - bracket J c e =
      bracket J (a-c) d + bracket J c (d-e) := by
  have hf : form J (d-e) = form J d - form J e := by
    funext i
    simp only [form,Pi.sub_apply,dotProduct_sub]
  unfold bracket
  rw [hf,dotProduct_sub,sub_dotProduct]
  ring

theorem rot_delta (J : Fin b → Fin b → ℤ) (X Y : Jet b) (l : Key b) :
    rot J Y.a Y.d Y.z l - rot J X.a X.d X.z l =
      Y.z-X.z - (bracket J (Y.a-X.a) Y.d + bracket J X.a (Y.d-X.d))/2 -
      bracket J (liftZ l) (Y.d-X.d) := by
  have hv := bracket_delta J Y.a Y.d X.a X.d
  have hw := bracket_delta J (liftZ l) Y.d (liftZ l) X.d
  rw [sub_self,show bracket J 0 Y.d = 0 by simp [bracket],zero_add] at hw
  unfold rot
  linarith only [hv,hw]

end
end Liouville.Tile
