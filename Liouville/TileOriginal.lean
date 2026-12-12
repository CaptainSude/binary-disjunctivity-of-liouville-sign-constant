import Liouville.TileRestored
namespace Liouville.Tile
open Finset Filter Tower Collision Polynomial
open scoped Classical
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {C : Coeff.Chart M}
  {b d n h : ℕ} {x y L Y t : ℝ}

theorem restored_error (D : Coeff.Normalized A C) :
    ∀ᶠ i in atTop, ∀ x ∈ Coeff.ends A D.U i, ∀ z : ℤ, ∀ j, Coeff.Near D.b 0
      (M.Z.hor ((A.D i).path x z) j -
        ((D.X.x-D.r) j i x).eval ((D.D.m i:ℝ)*z)) := by
  have hr := eventually_all.mpr (fun j =>
    fixed_eval (D.horizontal.degR j) (D.horizontal.fixedR j))
  filter_upwards [D.X.hor,Coeff.ends_mono D.sub A,D.D.huge 0,hr] with i hi hs hn hv x hx z j
  have hm : 0 < (D.D.m i:ℝ) := Nat.cast_pos.mpr (by simpa using hn)
  have hη : D.D.η i x z ∈ Γ := by
    have h := level_one one_pos (D.D.integral i x).2 z
    rwa [one_mul] at h
  have he : D.D.path i x ((D.D.m i:ℝ)*z) = (A.D i).path x z * D.D.η i x z := by
    rw [D.D.path_eq]
    change ((A.D i).path x * D.D.η i x) (1/(D.D.m i:ℝ)*(D.D.m i*z)) = _
    rw [← mul_assoc,div_mul_cancel₀ _ hm.ne',one_mul,Pi.mul_apply]
  obtain ⟨u,hu⟩ := M.Z.integral_h _ hη j
  have hq := hv j x hx ((D.D.m i:ℤ)*z)
  rw [Int.cast_mul,Int.cast_natCast] at hq
  obtain ⟨w,hw⟩ := Coeff.near_zero_iff.mp hq
  apply Coeff.near_zero_iff.mpr
  refine ⟨w-(D.b:ℤ)*u,?_⟩
  simp only [Pi.sub_apply,eval_sub,hi x (hs hx),he,C.hor,Pi.add_apply,hu]
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,← hw]
  ring

/-- Pull any horizontal character of the normalized path back to the original
window. The discrepancy is exactly polynomial and integral after scaling by b. -/
theorem pullback (D : Coeff.Normalized A C) (m : Fin M.h → ℤ) :
    ∀ᶠ i in atTop, ∀ x ∈ Coeff.ends A D.U i, ∀ Y : ℝ, 2 ≤ Y → Y ≤ x → x ≤ 2*Y →
      ∀ p : Polynomial ℝ, p.natDegree ≤ M.N →
        (∀ t, M.Z.FormValue ((A.D i).path x) m t = p.eval t) →
        Collision.Pullback p (Tower.Priming.window x (A.L i))
          (fun t => Collision.liftZ m ⬝ᵥ
            (fun j => ((D.X.x-D.r) j i x).eval (clock (D.D.width i) x Y t)))
          M.N D.b 2 0 := by
  have hd := eventually_all.mpr D.horizontal.degree
  filter_upwards [restored_error D,hd,Coeff.Rescaled.length_one A]
    with i hi hh hl x hx Y hY hxy _ p hp he
  exact restored_pullback (v:=fun t => M.Z.hor ((A.D i).path x t))
    (zero_lt_one.trans_le hl) hY hxy hp (fun j => hh j x hx) he (hi x hx)

end
end Liouville.Tile
