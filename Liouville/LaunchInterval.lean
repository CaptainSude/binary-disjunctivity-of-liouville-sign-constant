import Liouville.LaunchBins
namespace Liouville.Launch
open Finset Sliding Collision
noncomputable section
variable {H j : ℕ} {p : ℝ} {a : Pair}

/-- Both the divided sum and its longer comparison window fit in the
common coordinates assigned to their bucket. -/
theorem interval (hp : 0 < p) (hl : p ≤ a.2) (hu : (a.2:ℝ) < 2*p)
    (hs : 10 ≤ (H:ℝ)/p) (he : index H p a = j) :
    let x := origin H p j
    let N := span H p
    x ≤ a.1/a.2 ∧ (a.1+H)/a.2 ≤ x+N ∧
      N ≤ 10*((a.1+H)/a.2-a.1/a.2) ∧ (N:ℝ) ≤ 10*(H*(1/(a.2:ℝ))) ∧
      ∀ t : ℝ, |(a.2:ℝ)*t/length H - site H a.1| ≤ 1 → |t-x| ≤ 200*N := by
  have hq := hp.trans_le hl
  have hpos : 0 < (H:ℝ)/p := by linarith
  have hH := (div_pos_iff_of_pos_right hp).mp hpos
  have hL : 0 < length H := by unfold length; positivity
  have h₁ : (H:ℝ)/a.2 ≤ H/p := div_le_div_of_nonneg_left hH.le hp hl
  have h₂ : (H:ℝ)/p ≤ 2*(H/a.2) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hp hq]
    linarith only [mul_le_mul_of_nonneg_left hu.le hH.le]
  have e : 100*p*site H a.1/a.2*(H/p) = (a.1:ℝ)/a.2 := by
    unfold site length
    field_simp
  have hx : (origin H p j:ℝ) ≤ (a.1:ℝ)/a.2 := by
    apply (Nat.floor_le (mul_nonneg (Nat.cast_nonneg j) hpos.le)).trans
    rw [← e,← he]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by unfold site; positivity)) hpos.le
  have hx' : (a.1:ℝ)/a.2 ≤ (origin H p j:ℝ)+1+H/p := by
    have hi : 100*p*site H a.1/a.2 < (j:ℝ)+1 := by
      rw [← he]
      exact Nat.lt_floor_add_one _
    have hh : (j:ℝ)*(H/p) < (origin H p j:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [e,hh,mul_le_mul_of_nonneg_right hi.le hpos.le]
  have hn : 2*((H:ℝ)/p)+2 ≤ (span H p:ℝ) := by
    unfold span
    push_cast
    linarith only [Nat.le_ceil (2*((H:ℝ)/p))]
  have hn' : (span H p:ℝ) ≤ 2*((H:ℝ)/p)+3 := by
    unfold span
    push_cast
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*((H:ℝ)/p))]
  have ha := Nat.floor_le (by positivity : 0 ≤ (a.1:ℝ)/a.2)
  have hb := Nat.floor_le (by positivity : 0 ≤ ((a.1+H:ℕ):ℝ)/a.2)
  have hc := Nat.lt_floor_add_one (((a.1+H:ℕ):ℝ)/a.2)
  rw [Nat.floor_div_eq_div] at ha
  rw [Nat.floor_div_eq_div,Nat.cast_add,add_div] at hb hc
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← Nat.floor_div_eq_div (K:=ℝ)]
    exact Nat.le_floor hx
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    linarith only [hb,hx',hn,h₁]
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right _ _))]
    linarith only [hs,h₂,ha,hc,hn']
  · rw [← mul_div_assoc,mul_one]
    linarith only [hs,h₂,hn']
  intro t ht
  have heq : (t-(a.1:ℝ)/a.2) =
      ((a.2:ℝ)*t/length H - site H a.1)*(length H/a.2) := by
    unfold site
    field_simp
  have ht' : |t-(a.1:ℝ)/a.2| ≤ 100*(H/a.2) := by
    rw [heq,abs_mul,abs_of_pos (div_pos hL hq),← mul_div_assoc 100]
    exact mul_le_of_le_one_left (div_pos hL hq).le ht
  obtain ⟨hl',hu'⟩ := abs_le.mp ht'
  exact abs_le.mpr ⟨by linarith only [hs,h₁,hl',hx,hn],
    by linarith only [hs,h₁,hu',hx',hn]⟩

end
end Liouville.Launch
