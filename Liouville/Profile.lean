import Liouville.Conditioning

namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

theorem harm_lower {X : ℕ} (hx : 2 ≤ X) : 1/2 ≤ mass X (X^2) := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hs : Ico X (X+X) ⊆ Ico X (X^2) := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨hi,hj.trans_le (by nlinarith)⟩
  calc
    (1:ℝ)/2 = ∑ _ ∈ Ico X (X+X), 1/((X:ℝ)+X) := by
      rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,← mul_div_assoc]
      apply (eq_div_iff (by positivity)).mpr
      ring
    _ ≤ ∑ i ∈ Ico X (X+X), 1/((i:ℝ)+1) := by
      apply sum_le_sum
      intro i hi
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (mem_Ico.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

theorem price_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x * (-Real.log x) ∈ Set.Icc (0:ℝ) (2 * Real.sqrt x) := by
  refine ⟨mul_nonneg hx (neg_nonneg.mpr (Real.log_nonpos hx hu)),?_⟩
  rcases hx.eq_or_lt with hz|hp
  · simp [← hz]
  have hs := Real.sqrt_pos.mpr hp
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv,Real.log_sqrt hx] at hl
  have he := mul_le_mul_of_nonneg_left hl hx
  have eq : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
    rw [← div_eq_mul_inv,div_eq_iff hs.ne',← pow_two,Real.sq_sqrt hx]
  linarith

theorem price_limit {f : ℕ → ℝ} {x : ℝ} (hf : Tendsto f atTop (𝓝 x))
    (hb : ∀ᶠ n in atTop, f n ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => f n * (-Real.log (f n))) atTop (𝓝 (x * (-Real.log x))) := by
  by_cases hx : x = 0
  · subst x
    rw [zero_mul]
    have ht : Tendsto (fun n => 2 * Real.sqrt (f n)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto _).comp hf).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (hb.mono fun _ h => (price_bound h.1 h.2).1)
      (hb.mono fun _ h => (price_bound h.1 h.2).2)
  exact hf.mul (hf.log hx).neg

variable {T : Type} [Fintype T]

theorem law_unit {X Y : ℕ} (hp : 0 < mass X Y) (w : ℕ → T) (z : T) :
    law X Y w z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨law_nonneg X Y w hp z,(single_le_sum (f := law X Y w)
    (fun i _ => law_nonneg X Y w hp i) (mem_univ z)).trans_eq (law_total X Y w hp)⟩

variable {X : ℕ → ℕ}

omit [Fintype T] in
theorem law_shift_diff (hx : Tendsto X atTop atTop) (w : ℕ → T) (z : T) (r : ℕ) :
    Tendsto (fun n => dist (law (X n) ((X n)^2) (fun i => w (i+r)) z)
      (law (X n) ((X n)^2) w z)) atTop (𝓝 0) := by
  classical
  let f := fun i => if w i = z then (1:ℝ) else 0
  have hf (i) : |f i| ≤ 1 := by unfold f; split <;> norm_num
  have ht : Tendsto (fun n => 1/((X n:ℝ)+1) * ((2*r:ℕ):ℝ) * 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hx).mul_const ((2*r:ℕ):ℝ)).mul_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
  have hm := harm_lower hn
  have hp : 0 < mass (X n) ((X n)^2) := by linarith
  rw [Real.dist_eq,law,law,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (shift_bound f hf (X n) ((X n)^2) r).trans ?_
  rw [mul_assoc]
  nlinarith [show 0 ≤ 1/((X n:ℝ)+1) * ((2*r:ℕ):ℝ) by positivity,
    mul_nonneg (show 0 ≤ 1/((X n:ℝ)+1) * ((2*r:ℕ):ℝ) by positivity)
      (show 0 ≤ 2 * mass (X n) ((X n)^2) - 1 by linarith)]

theorem entropy_limit (hx : Tendsto X atTop atTop) (w : ℕ → T) (p : T → ℝ)
    (hw : ∀ z, Tendsto (fun n => law (X n) ((X n)^2) w z) atTop (𝓝 (p z))) :
    Tendsto (fun n => entropy (X n) ((X n)^2) w) atTop (𝓝 (∑ z, p z * (-Real.log (p z)))) := by
  unfold entropy
  apply tendsto_finset_sum
  intro z _
  apply price_limit (hw z)
  filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
  exact law_unit (lt_of_lt_of_le (by norm_num) (harm_lower hn)) _ _

abbrev WordIndex := Σ l, Signs l

theorem extract_laws (hx : Tendsto X atTop atTop) :
    ∃ (φ : ℕ → ℕ) (p : WordIndex → ℝ), StrictMono φ ∧
      ∀ l z, Tendsto (fun n => law (X (φ n)) ((X (φ n))^2) (history 0 l) z)
        atTop (𝓝 (p ⟨l,z⟩)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx.eventually (eventually_ge_atTop 2))
  let F := fun n (w : WordIndex) =>
    law (X (n+N)) ((X (n+N))^2) (history 0 w.1) w.2
  have hb (n : ℕ) : F n ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => 1) := by
    have he (w : WordIndex) : F n w ∈ Set.Icc (0:ℝ) 1 :=
      law_unit (lt_of_lt_of_le (by norm_num) (harm_lower (hN (n+N) (by omega)))) _ _
    exact ⟨fun w => (he w).1, fun w => (he w).2⟩
  obtain ⟨p,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hb
  exact ⟨fun n => φ n + N,p,fun _ _ h => Nat.add_lt_add_right (hφ h) N,
    fun l z => tendsto_pi_nhds.mp ht ⟨l,z⟩⟩

theorem extract_profile (hx : Tendsto X atTop atTop) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ), StrictMono φ ∧
      (∀ b l, Tendsto (fun n => entropy (X (φ n)) ((X (φ n))^2) (history b l))
        atTop (𝓝 (H l))) ∧
      (∀ b p l, Tendsto (fun n => entropy (X (φ n)) ((X (φ n))^2) (earlier b p l))
        atTop (𝓝 (H p))) := by
  obtain ⟨φ,q,hφ,hq⟩ := extract_laws hx
  have hg := hx.comp hφ.tendsto_atTop
  have hn (b l : ℕ) (z : Signs l) :
      Tendsto (fun n => law (X (φ n)) ((X (φ n))^2) (history b l) z)
        atTop (𝓝 (q ⟨l,z⟩)) := by
    have he : history b l = fun i => history 0 l (i+b) := by
      funext i j
      simp [history]
    rw [he]
    refine (hq l z).congr_dist ?_
    exact (law_shift_diff hg (history 0 l) z b).congr (fun _ => dist_comm _ _)
  refine ⟨φ,fun l => ∑ z : Signs l, q ⟨l,z⟩ * (-Real.log (q ⟨l,z⟩)), hφ,
    fun b l => entropy_limit hg _ (fun z => q ⟨l,z⟩) (hn b l),?_⟩
  intro b p l
  apply entropy_limit hg _ (fun z => q ⟨p,z⟩)
  intro z
  refine (hn b p z).congr_dist ?_
  have he : history b p = fun i => earlier b p l (i+l) := by
    funext i j
    unfold history earlier
    congr 1
    omega
  rw [he]
  exact law_shift_diff hg (earlier b p l) z l

end
end Liouville.Residues
