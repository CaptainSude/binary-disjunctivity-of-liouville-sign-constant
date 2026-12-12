import Liouville.CoeffPaint

namespace Liouville.Tile
open Finset Filter Topology Collision
noncomputable section

/-- Equal closed cells on [-1/5,1/5]. Adjacent cells share an endpoint. -/
def grid (n : ℕ) : Cells where
  ids := range n
  left i := -1/5 + (i:ℝ)*(2/5/n)
  right i := -1/5 + ((i:ℝ)+1)*(2/5/n)
  positive := by
    intro i hi
    have hn : 0 < n := (Nat.zero_le i).trans_lt (mem_range.mp hi)
    have h := mul_lt_mul_of_pos_right (by linarith : (i:ℝ) < i+1)
      (by positivity : (0:ℝ) < 2/5/n)
    linarith only [h]
  ordered := by
    intro i hi j hj hij
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))

theorem grid_width {n : ℕ} (_hn : 0 < n) (i : ℕ) :
    (grid n).width i = (2:ℝ)/5/n := by
  simp only [Cells.width,grid]
  ring

theorem grid_cover {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : |t| ≤ 1/5) :
    ∃ i ∈ (grid n).ids, t ∈ Set.Icc ((grid n).left i) ((grid n).right i) := by
  let w := (2:ℝ)/5/n
  have hw : 0 < w := by unfold w; positivity
  have he : (n:ℝ)*w = 2/5 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  by_cases h : t+1/5 < n*w
  · let i := ⌊(t+1/5)/w⌋₊
    have hi : i < n := (Nat.floor_lt (div_nonneg (by linarith) hw.le)).mpr
      ((div_lt_iff₀ hw).mpr h)
    have hlo : (i:ℝ)*w ≤ t+1/5 :=
      (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (by linarith) hw.le))
    have hhi : t+1/5 < ((i:ℝ)+1)*w :=
      (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
    exact ⟨i,mem_range.mpr hi,
      show -1/5 + (i:ℝ)*w ≤ t from by linarith,
      show t ≤ -1/5 + ((i:ℝ)+1)*w from by linarith⟩
  have hi : n-1 ∈ (grid n).ids := mem_range.mpr (by omega)
  have hi' : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
  have hr : (grid n).right (n-1) = t := by
    change -1/5 + (((n-1:ℕ):ℝ)+1)*w = t
    rw [hi']
    linarith
  exact ⟨n-1,hi,((grid n).positive _ hi).le.trans hr.le,hr.ge⟩

theorem grid_bounds {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i ∈ (grid n).ids) :
    -1/5 ≤ (grid n).left i ∧ (grid n).right i ≤ 1/5 := by
  have hj : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
  have h := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (2:ℝ)/5/n)
  rw [mul_div_cancel₀ _ (by positivity)] at h
  simp only [grid]
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem grid_scale {Y : ℕ → ℝ} (hy : Tendsto Y atTop atTop) (B : ℕ) :
    ∃ n : ℕ → ℕ, (∀ i, 0 < n i) ∧ Tendsto (fun i => (2:ℝ)/5/n i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, 1/(Y i)^(B+3) ≤ (2:ℝ)/5/n i ∧ (2:ℝ)/5/n i ≤ 1/(Y i)^(B+1) := by
  let n (i : ℕ) := ⌊(Y i)^(B+2)⌋₊ + 1
  have hn (i : ℕ) : 0 < n i := Nat.succ_pos _
  have ht : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ _)
      (tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by omega : B+2 ≠ 0)).comp hy))
  refine ⟨n,hn,tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht),?_⟩
  filter_upwards [hy.eventually (eventually_ge_atTop 5)] with i hi
  have hy₁ : 1 ≤ Y i := by linarith
  have hy₀ : 0 < Y i := by linarith
  have hm : 0 < (n i:ℝ) := Nat.cast_pos.mpr (hn _)
  have hn₁ : (n i:ℝ) ≤ (Y i)^(B+2)+1 := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hn₂ : (Y i)^(B+2) < (n i:ℝ) := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  constructor
  · rw [div_le_div_iff₀ (by positivity) hm,pow_succ _ (B+2)]
    have h₁ := one_le_pow₀ hy₁ (n := B+2)
    linarith only [hn₁,h₁,mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (Y i)^(B+2))]
  rw [div_le_div_iff₀ hm (by positivity)]
  linarith only [hn₂,pow_le_pow_right₀ hy₁ (by omega : B+1 ≤ B+2),
    (by positivity : 0 ≤ (Y i)^(B+1))]

end
end Liouville.Tile
