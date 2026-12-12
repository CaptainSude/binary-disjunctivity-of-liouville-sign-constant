import Liouville.TileDifferentiate
import Liouville.TileInput
import Liouville.TileLocal
namespace Liouville.Tile
open Finset Tower Filter Collision
noncomputable section

/-- First-order parametrization of the common edge time, with derivative
equal to the logarithmic speed at the chosen point. -/
private def line (t Y r : ℝ) := t + r*(t/Y)

private theorem line_deriv (t Y : ℝ) : HasDerivAt (line t Y) (t/Y) 0 := by
  simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (t/Y)).const_add t)

private theorem eval_deriv (a : Polynomial ℝ) (t Y : ℝ) :
    HasDerivAt (fun r => a.eval (line t Y r)) (a.derivative.eval t*(t/Y)) 0 := by
  have h := (a.hasDerivAt (line t Y 0)).comp 0 (line_deriv t Y)
  rw [show line t Y 0 = t by simp [line]] at h
  exact h

private theorem dilated_deriv (a : Polynomial ℝ) {W x Y s q t : ℝ}
    (h : clock W x Y s = q*t) :
    HasDerivAt (fun r => a.eval (q*line t Y r)) (speed W x Y a s) 0 := by
  have he := (a.hasDerivAt (q*line t Y 0)).comp 0 ((line_deriv t Y).const_mul q)
  rw [show line t Y 0 = t by simp [line],← h,← mul_div_assoc,← h] at he
  rw [speed,euler,Polynomial.eval_mul,Polynomial.eval_X,mul_comm,mul_div_assoc]
  exact he

variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I} {δ : ℝ}
  {b d m : ℕ} {J : Fin b → Fin b → ℤ} {R : ℕ → ℕ} {W : ℕ → ℝ}
  {a : Fin b → Coeff.Field ℝ} {z : Coeff.Field ℝ}
  {L : Fin b → Coeff.Field I} {Z : Coeff.Field I}

/-- Every fitted block inherits the coordinate relations with one
uniform bound for the values and the derivatives of the left errors. -/
theorem links (hh : Coeff.Many A E δ)
    (hw : ∀ᶠ i in atTop, 0 < W i ∧ W i ≤ 2*R i)
    (hl : Law A E J m a z L Z) (hb : Bounded A E W d L Z) :
    ∃ K : ℝ, ∀ᶠ i in atTop, ∀ T : Block, Fits A E i T →
      T.Links J m K (observe W a z i T) := by
  obtain ⟨B,_,hB⟩ := left_derivative d A.ep
  refine ⟨max A.ε B,?_⟩
  filter_upwards [hh.2,hw,hl,hb,A.grows.eventually (eventually_ge_atTop 2)]
    with i _ hw' hl' hb' hY T fit
  obtain ⟨_,_,_,hy,_,hpos,hfit⟩ := fit
  have hY' : 1 ≤ T.Y := by linarith
  intro k hk e he u v hu _ hshift
  obtain ⟨l,hl,hk',he'⟩ := (hfit k e).mp he
  let x := (A.D i).src l
  let y := (A.D i).dst l
  let q := ((A.D i).q l:ℝ)
  let p := ((A.D i).p l:ℝ)
  have hx : T.pos e.1 = x := by
    rw [he']
    exact hpos x (mem_union_left _ (mem_image.mpr ⟨l,hl,rfl⟩))
  have hy : T.pos e.2 = y := by
    rw [he']
    exact hpos y (mem_union_right _ (mem_image.mpr ⟨l,hl,rfl⟩))
  obtain ⟨hs,ht⟩ := T.endpoints k hk e he
  obtain ⟨hx₀,hx₁⟩ := T.loc _ hs
  have hy₀ := (T.loc _ ht).1
  rw [hx] at hx₀ hx₁
  rw [hy] at hy₀
  have hx' := T.positive.trans_le hx₀
  have hy' := T.positive.trans_le hy₀
  rw [hk'] at hk
  have hq : 0 < q := T.posP.trans_le (T.dyadic _ (mem_product.mp hk).2).1
  have hp : 0 < p := T.posP.trans_le (T.dyadic _ (mem_product.mp hk).1).1
  let t := clock (W i) x T.Y u / q
  have hqt : clock (W i) x T.Y u = q*t := (mul_div_cancel₀ _ hq.ne').symm
  rw [hx,hy,hk'] at hshift
  have hpt : clock (W i) y T.Y v = p*t :=
    clock_shift hx' hy' T.positive (Nat.cast_pos.mp hp) (Nat.cast_pos.mp hq) hshift
  have ht : |q*t/W i - x| ≤ 1 := clock_near hw'.1 hx'.le hx₁ hY' hq hu
  have ht' : 0 ≤ t := by
    have hw₀ := hw'.1
    unfold t clock
    positivity
  obtain ⟨g,c,hg,hlaw⟩ := hl' l hl
  obtain ⟨hL,hZ,hval⟩ := hb' l hl
  have hder := fun f => hB f q (W i) x T.Y hq hw'.1 hY' hx₁
  unfold observe
  rw [hx,hy]
  refine differentiate J (t:=0)
    (x:=fun r => values a i x (q*line t T.Y r))
    (y:=fun r => values a i y (p*line t T.Y r))
    (a:=fun r => values L i l (line t T.Y r))
    (u:=fun r => (z i x).eval (q*line t T.Y r))
    (v:=fun r => (z i y).eval (p*line t T.Y r))
    (z:=fun r => (Z i l).eval (line t T.Y r))
    (g:=g) (c:=c) _ _
    (d:=fun j => (L j i l).derivative.eval t * (t/T.Y))
    (w:=(Z i l).derivative.eval t * (t/T.Y))
    ?_ ?_ (fun j => dilated_deriv (a j i x) hqt)
    (fun j => dilated_deriv (a j i y) hpt)
    (dilated_deriv (z i x) hqt) (dilated_deriv (z i y) hpt)
    (fun j => eval_deriv (L j i l) t T.Y) (eval_deriv (Z i l) t T.Y)
    ?_ ?_ hg ?_ (fun r => (hlaw (line t T.Y r)).1) (fun r => (hlaw (line t T.Y r)).2)
  · simp only [point,line,zero_mul,add_zero,hqt]
    rfl
  · simp only [point,line,zero_mul,add_zero,hpt]
    rfl
  · intro j
    simp only [values,line,zero_mul,add_zero]
    exact ((hval t ht).1 j).trans (le_max_left _ _)
  · intro j
    exact (hder _ (hL j) (fun s hs => (hval s hs).1 j) t ht ht').trans (le_max_right _ _)
  exact (hder _ hZ (fun s hs => (hval s hs).2) t ht ht').trans (le_max_right _ _)

end
end Liouville.Tile
