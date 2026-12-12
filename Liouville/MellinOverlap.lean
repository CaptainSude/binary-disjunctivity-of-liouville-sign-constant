import Liouville.MellinTruncate
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

variable {J n : ℕ} {s : Torus}

theorem spread (hx : 0 < X) (hm : m ∈ mids X J) (hn : n ∈ mids X J) :
    pos X m - pos X n ≤ 7 := by
  obtain ⟨ha,_,hb⟩ := mem_filter.mp hm
  obtain ⟨hc,hd,_⟩ := mem_filter.mp hn
  have hp := (mem_Ioc.mp ha).1
  have hq := (mem_Ioc.mp hc).1
  have hj : 0 < J := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hd; simp at hd; omega
  have hl : m ≤ 8*n := by
    apply Nat.le_of_mul_le_mul_left _ hj
    nlinarith
  have he := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/n by positivity)
  unfold pos
  rw [Real.log_div (by positivity) (by positivity)] at he
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
  linarith [(div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (show (m:ℝ) ≤ 8*n by exact_mod_cast hl)]

theorem overlap (hx : 0 < X) (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hm : m ∈ mids X J) (hn : n ∈ mids X J) (ha : sensed X H u s m)
    (hb : sensed X H u s n) : J*m ≤ J*n+4*H := by
  obtain ⟨a,hat,hae⟩ := ha
  obtain ⟨b,hbt,hbe⟩ := hb
  have hc := ratio_bounds hh hu
  have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hc.1)
  have ht : Set.Icc (-1:ℝ) 1 ⊆ Set.Ioc (-16:ℝ) (-16+32) := by
    intro t h
    constructor <;> linarith [h.1,h.2]
  have hd : pos X m - pos X n ∈ Set.Ioc (-16:ℝ) (-16+32) := by
    constructor <;> linarith [spread hx hm hn,spread hx hn hm]
  have he : (↑(b-a) : Torus) = ↑(pos X m - pos X n) := by
    rw [AddCircle.coe_sub,AddCircle.coe_sub,hae,hbe]
    abel
  have heq : pos X m - pos X n ∈ Set.Icc (b-a) (b-a) := by
    rw [← restrict_project (T:=(32:ℝ)) (a:=(-16:ℝ)) (show Set.Icc (b-a) (b-a) ⊆ _ by
      intro t h
      apply ht
      constructor <;> linarith [hat.1,hat.2,hbt.1,hbt.2,h.1,h.2,hc.2])]
    exact ⟨hd,b-a,⟨le_rfl,le_rfl⟩,he⟩
  have hp := (mem_Ioc.mp (mem_filter.mp hm).1).1
  have hq := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hg : Real.log ((m:ℝ)/n) ≤ Real.log (ratio X H u) := by
    unfold pos at heq
    rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)] at heq
    rw [Real.log_div (by positivity) (by positivity)]
    linarith [heq.2,hbt.2,hat.1]
  have hk := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp
    ((Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le hc.1)).mp hg)
  have hw : (J:ℝ)*n ≤ 4*X := by exact_mod_cast (mem_filter.mp hn).2.2
  have hh' := mul_le_mul_of_nonneg_right hw (show 0 ≤ (H:ℝ)/X by positivity)
  rw [mul_assoc (4:ℝ),mul_div_cancel₀ _ (by positivity)] at hh'
  have hl' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (show 0 ≤ (H:ℝ)/X by positivity) hu.2) (show 0 ≤ (J:ℝ)*n by positivity)
  unfold ratio at hk
  exact_mod_cast (show (J:ℝ)*m ≤ J*n+4*(H:ℝ) by
    linarith only [hh',hl',mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) J)])

end
end Liouville.Mellin
