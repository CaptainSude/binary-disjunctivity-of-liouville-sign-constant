import Liouville.LaunchBase
namespace Liouville.Launch
open Finset Sliding Collision
noncomputable section
variable {X H i j : ℕ} {S Q : Finset ℕ} {p : ℝ} {a b : Pair}

theorem origin_mono (hs : 10 ≤ (H:ℝ)/p) : Monotone (origin H p) := by
  intro i j hij
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by linarith))

theorem separated (hs : 10 ≤ (H:ℝ)/p) (he : i+500 ≤ j) :
    origin H p i + 100*span H p ≤ origin H p j := by
  have ht : 0 ≤ (H:ℝ)/p := by linarith
  have hu : (i:ℝ)+500 ≤ j := by exact_mod_cast he
  have hb := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)
  have ha := Nat.floor_le (mul_nonneg (Nat.cast_nonneg i) ht)
  apply Nat.le_floor
  unfold origin span
  push_cast
  linarith only [hs,hb,ha,mul_le_mul_of_nonneg_right hu ht]

theorem bounds (h : Spaced X H S) (hb : band p Q)
    (hs : 10 ≤ (H:ℝ)/p) (hy : 10 ≤ size X H) (ha : a ∈ S ×ˢ Q) :
    let j := index H p a
    base X p ≤ origin H p j ∧ origin H p j < 16*base X p ∧ (j:ℝ) ≤ 200*size X H := by
  obtain ⟨hx,hq⟩ := mem_product.mp ha
  obtain ⟨hp,_,hQ⟩ := hb
  obtain ⟨_,h₁,h₂⟩ := (hQ _).mp hq
  have hq' := hp.trans_le h₁
  have ht : 0 < (H:ℝ)/p := by linarith
  have hH := (div_pos_iff_of_pos_right hp).mp ht
  obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp (h.inside hx)
  have hd : 0 < length H := by unfold length; positivity
  have hlu : size X H ≤ site H a.1 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hx₁) hd.le
  have hup : site H a.1 ≤ 2*size X H := by
    unfold size site
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd.le
    exact_mod_cast (by omega : a.1 ≤ 2*X)
  have hpos : 0 ≤ site H a.1 := by linarith
  have hbound : (index H p a:ℝ) ≤ 200*size X H :=
    bucket_bound hp h₁ hpos hup
  have hl : 50*size X H ≤ 100*p*site H a.1/a.2 := by
    rw [le_div_iff₀ hq']
    linarith only [mul_le_mul_of_nonneg_left h₂.le (by linarith : 0 ≤ size X H),
      mul_le_mul_of_nonneg_left hlu hp.le]
  have hj : 25*size X H ≤ (index H p a:ℝ) := by
    unfold index bucket
    linarith only [hy,hl,Nat.lt_floor_add_one (100*p*site H a.1/a.2)]
  have he : (X:ℝ)/(4*p) = 25*size X H*(H/p) := by
    unfold size site length
    field_simp
    ring
  refine ⟨?_,?_,hbound⟩
  · unfold origin base
    rw [he]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hj ht.le)
  unfold origin base
  rw [he,Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) ht.le)]
  push_cast
  have hg : 10*10 ≤ size X H*((H:ℝ)/p) :=
    mul_le_mul hy hs (by norm_num) (by linarith)
  linarith only [hg,Nat.lt_floor_add_one (25*size X H*(H/p)),
    mul_le_mul_of_nonneg_right hbound ht.le]

theorem unique (h : Spaced X H S) (hb : band p Q) (hs : 10 ≤ (H:ℝ)/p)
    (ha : a ∈ S ×ˢ Q) (hb' : b ∈ S ×ˢ Q) (hi : index H p a = index H p b)
    (he : a.2 = b.2) : a = b := by
  obtain ⟨hx,hq⟩ := mem_product.mp ha
  have hy := (mem_product.mp hb').1
  obtain ⟨_,h₁,h₂⟩ := (hb.2.2 _).mp hq
  have hp := hb.1
  have ht : 0 < (H:ℝ)/p := by linarith
  have hH := (div_pos_iff_of_pos_right hp).mp ht
  have hd : 0 < length H := by unfold length; positivity
  have sep (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) :
      bucket p (site H x) a.2 ≠ bucket p (site H y) a.2 := by
    apply bucket_distinct hp ⟨h₁,h₂.le⟩ (div_nonneg (Nat.cast_nonneg _) hd.le)
    unfold site
    rw [le_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne',one_mul]
    unfold length
    exact_mod_cast h.apart x hx y hy hlt
  unfold index at hi
  rw [← he] at hi
  apply Prod.ext _ he
  exact le_antisymm (le_of_not_gt fun hlt => sep _ _ hy hx hlt hi.symm)
    (le_of_not_gt fun hlt => sep _ _ hx hy hlt hi)

end
end Liouville.Launch
