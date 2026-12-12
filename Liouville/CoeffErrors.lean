import Liouville.CoeffExactScale

namespace Liouville.Coeff
open Filter Finset
noncomputable section

/-- Uniform coefficient errors at order j. The exponent B is fixed as i
varies, and can depend on the coefficient under consideration. -/
def Small (Y R : ℕ → ℕ) (j : ℕ) {α : Type} (V : ℕ → Finset α)
    (a : ℕ → α → ℝ) : Prop :=
  ∃ B : ℕ, ∀ᶠ i in atTop, ∀ x ∈ V i, |a i x| ≤ (Y i:ℝ)^B/(R i:ℝ)^j

namespace Small
variable {Y R : ℕ → ℕ} {j k : ℕ} {α β : Type} {V : ℕ → Finset α}
  {a b : ℕ → α → ℝ}

theorem zero : Small Y R j V (fun _ _ => 0) := by
  refine ⟨0,?_⟩
  filter_upwards with i x _
  rw [abs_zero]
  positivity

theorem congr (h : Small Y R j V a) (he : ∀ᶠ i in atTop, ∀ x ∈ V i, a i x = b i x) :
    Small Y R j V b := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [hB,he] with i hi hi' x hx
  rw [← hi' x hx]
  exact hi x hx

theorem mono {W : ℕ → Finset α} (h : Small Y R j V a)
    (hV : ∀ᶠ i in atTop, W i ⊆ V i) : Small Y R j W a := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [hB,hV] with i hi hi' x hx
  exact hi x (hi' hx)

theorem pull {W : ℕ → Finset β} (h : Small Y R j V a) (f : ℕ → β → α)
    (hf : ∀ᶠ i in atTop, ∀ x ∈ W i, f i x ∈ V i) :
    Small Y R j W (fun i x => a i (f i x)) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [hB,hf] with i hi hi' x hx
  exact hi _ (hi' x hx)

theorem mul (h : Small Y R j V a) (g : Small Y R k V b) :
    Small Y R (j+k) V (fun i x => a i x*b i x) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := g
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with i ha hb x hx
  rw [abs_mul,pow_add,pow_add,← div_mul_div_comm]
  exact mul_le_mul (ha x hx) (hb x hx) (abs_nonneg _) (by positivity)

theorem const (c : ℝ) (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) :
    Small Y R 0 V (fun _ _ => c) := by
  refine ⟨1,?_⟩
  filter_upwards [hy.eventually (eventually_ge_atTop |c|)] with i hi x _
  simpa only [pow_one,pow_zero,div_one] using hi

theorem const_mul (h : Small Y R j V a) (c : ℝ)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) :
    Small Y R j V (fun i x => c*a i x) := by
  simpa only [Nat.zero_add] using (const c hy).mul h

theorem mul_const (h : Small Y R j V a) (c : ℝ)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) :
    Small Y R j V (fun i x => a i x*c) := h.mul (const c hy)

theorem neg (h : Small Y R j V a) : Small Y R j V (fun i x => -a i x) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [hB] with i hi x hx
  rw [abs_neg]
  exact hi x hx

theorem add (h : Small Y R j V a) (g : Small Y R j V b)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) :
    Small Y R j V (fun i x => a i x+b i x) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := g
  refine ⟨max A B+1,?_⟩
  filter_upwards [hA,hB,hy.eventually (eventually_ge_atTop 2)] with i ha hb hy' x hx
  have hy1 : 1 ≤ (Y i:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 2) hy'
  apply ((abs_add_le _ _).trans (add_le_add (ha x hx) (hb x hx))).trans
  rw [← add_div,pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (add_le_add (pow_le_pow_right₀ hy1 (le_max_left A B))
    (pow_le_pow_right₀ hy1 (le_max_right A B))).trans
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hy' (by positivity)

theorem sub (h : Small Y R j V a) (g : Small Y R j V b)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) :
    Small Y R j V (fun i x => a i x-b i x) := by
  simpa only [sub_eq_add_neg] using h.add g.neg hy

theorem sum (S : Finset β) (f : β → ℕ → α → ℝ)
    (hf : ∀ t ∈ S, Small Y R j V (f t))
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) :
    Small Y R j V (fun i x => ∑ t ∈ S, f t i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (Y := Y) (R := R) (j := j) (V := V))
  | @insert t S ht ih =>
    simp only [sum_insert ht]
    exact (hf t (mem_insert_self t S)).add
      (ih (fun u hu => hf u (mem_insert_of_mem hu))) hy

/-- At positive order every fixed real multiple of the error is
eventually less than one, uniformly over all vertices. -/
theorem scaled_lt_one (h : Small Y R j V a) (c : ℝ) (hj : 0 < j)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hr : ∀ s : ℕ, ∀ᶠ i in atTop, (Y i)^s ≤ R i) :
    ∀ᶠ i in atTop, ∀ x ∈ V i, |c*a i x| < 1 := by
  obtain ⟨B,hB⟩ := h
  filter_upwards [hB,hy.eventually (eventually_gt_atTop |c|),hr (B+1)] with i ha hy' hr' x hx
  have hy0 : 0 < (Y i:ℝ) := (abs_nonneg _).trans_lt hy'
  have hR : (Y i:ℝ)^(B+1) ≤ (R i:ℝ) := by exact_mod_cast hr'
  have hr0 : 0 < (R i:ℝ) := lt_of_lt_of_le (by positivity) hR
  have hr1 : 1 ≤ (R i:ℝ) := by
    have : 0 < R i := by exact_mod_cast hr0
    exact_mod_cast this
  have hrj : (R i:ℝ) ≤ (R i:ℝ)^j := by
    simpa only [pow_one] using pow_le_pow_right₀ hr1 (show 1 ≤ j from hj)
  rw [abs_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ha x hx) (abs_nonneg _))
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  apply lt_of_lt_of_le _ (hR.trans hrj)
  rw [pow_succ,mul_comm |c|]
  exact mul_lt_mul_of_pos_left hy' (by positivity)

/-- A positive-order error lying in a fixed rational lattice vanishes
once the scale separates from every power of Y. -/
theorem zero_of_near {b : ℕ} (h : Small Y R j V a) (hb : 0 < b) (hj : 0 < j)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hr : ∀ s : ℕ, ∀ᶠ i in atTop, (Y i)^s ≤ R i)
    (hq : ∀ᶠ i in atTop, ∀ x ∈ V i, Near b 0 (a i x)) :
    ∀ᶠ i in atTop, ∀ x ∈ V i, a i x = 0 := by
  filter_upwards [h.scaled_lt_one b hj hy hr,hq] with i hi hq' x hx
  obtain ⟨n,hn⟩ := hq' x hx
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at hn
  have hs := hi x hx
  rw [hn] at hs
  have hn' : |n| < 1 := by exact_mod_cast hs
  rw [abs_lt] at hn'
  have hz : n = 0 := by omega
  rw [hz,Int.cast_zero] at hn
  exact (mul_eq_zero.mp hn).resolve_left (by positivity)

end Small
end
end Liouville.Coeff
