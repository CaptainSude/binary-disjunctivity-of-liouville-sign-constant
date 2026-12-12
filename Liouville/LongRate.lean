import Liouville.LabelRate
namespace Liouville
open Filter Topology Residues
noncomputable section

theorem prefix_entropy {x B L : ℕ} (hm : 0 < mass x (x^2)) (h : B ≤ L) (D : Tape) :
    entropy x (x^2) (labels D B) ≤ entropy x (x^2) (labels D L) :=
  entropy_project hm (labels D L) (fun z (i : Fin B) => z ⟨i.val,i.isLt.trans_le h⟩)

def priceFactor (a : ℕ) := Real.log 2 + a*Real.log 3

theorem price_pos (a : ℕ) : 0 < priceFactor a := by
  exact add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))

theorem small_rate {x B a : ℕ} {ε : ℝ} (he : 0 < ε) (hx : 2 ≤ x)
    (ha : 0 < a) (hb : a ≤ B) (hprice : Real.log 2 + 1 ≤ a*(ε/16))
    (hsize : (B:ℝ)/((x:ℝ)+1) ≤ 1/(8*priceFactor a)) (D : Tape)
    (hd : entropy x (x^2) (labels D a) ≤ a*(ε/16)) :
    (entropy x (x^2) (labels D B) + Real.log 2) / B ≤ ε/2 := by
  let m := B/a+1
  have h1 : B ≤ m*a := by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ _ ha).le
  have h2 : m*a ≤ 2*B := by
    unfold m
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self B a
    omega
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have ht := price_pos a
  have h3 : 1/((x:ℝ)+1) * ((2*(m*a):ℕ):ℝ) * priceFactor a / mass x (x^2) ≤ 1 := by
    rw [div_le_iff₀ hm,one_mul]
    apply le_trans _ (harm_lower hx)
    have h4 : ((2*(m*a):ℕ):ℝ) ≤ 4*B := by exact_mod_cast (by omega : 2*(m*a) ≤ 4*B)
    have h5 := (le_div_iff₀ (by positivity : 0 < 8*priceFactor a)).mp hsize
    rw [← mul_div_right_comm,← mul_div_right_comm,div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h5
    linarith [mul_le_mul_of_nonneg_right h4 ht.le]
  have hc := (prefix_entropy hm h1 D).trans (chunks_bound hm D (rfl : m*a=m*a))
  have h6 : entropy x (x^2) (labels D B) ≤ (m:ℝ)*(a*(ε/8)) := by
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold priceFactor at h3
    linarith
  have hb' : 0 < (B:ℝ) := by exact_mod_cast ha.trans_le hb
  rw [div_le_iff₀ hb']
  have h2' : (m:ℝ)*a ≤ 2*B := by exact_mod_cast h2
  linarith [mul_le_mul_of_nonneg_right h2' he.le,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) he.le,mul_pos hb' he]

variable {X : ℕ → ℕ} {D : Marks}

theorem LowRate.uniform (h : LowRate X D) (hx : Tendsto X atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℕ, 0 < a ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ B ≥ a,
    (B:ℝ)/((X n:ℝ)+1) ≤ ρ →
    (entropy (X n) (X n^2) (labels (D n) B) + Real.log 2) / B ≤ ε/2 := by
  have ht : ∀ᶠ a : ℕ in atTop, Real.log 2 + 1 ≤ a*(ε/16) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((Real.log 2+1)/(ε/16)))] with a ha
    exact (div_le_iff₀ (by positivity)).mp ha
  obtain ⟨a,ha,hp,hg⟩ := ((eventually_ge_atTop 1).and (ht.and (h (ε/16) (by positivity)))).exists
  refine ⟨a,ha,1/(8*priceFactor a),by have := price_pos a; positivity,?_⟩
  filter_upwards [hg,hx.eventually (eventually_ge_atTop 2)] with n hn hX
  exact fun _ hb hs => small_rate he hX ha hb hp hs _ hn

theorem LowRate.growing (h : LowRate X D) (hx : Tendsto X atTop atTop)
    {B : ℕ → ℕ} (hb : Tendsto B atTop atTop)
    (hs : Tendsto (fun n => (B n:ℝ)/((X n:ℝ)+1)) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (entropy (X n) (X n^2) (labels (D n) (B n)) + Real.log 2) / B n ≤ ε/2 := by
  obtain ⟨a,_,ρ,hρ,hu⟩ := h.uniform hx he
  filter_upwards [hu,hb.eventually (eventually_ge_atTop a),(tendsto_order.mp hs).2 ρ hρ]
    with n hn ha hr
  exact hn _ ha hr.le

end
end Liouville
