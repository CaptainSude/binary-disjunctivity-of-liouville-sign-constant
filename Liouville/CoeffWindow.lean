import Liouville.CoeffDilate

namespace Liouville.Coeff
open Filter Finset Tower Polynomial
noncomputable section

/-- Newton interpolation at separated nodes. If the nodes are at distance
O(Y) from zero, every coefficient costs at most one factor of Y per
degree. The constant is uniform over the choice of nodes and polynomial. -/
theorem interpolation_coeff (N : ℕ) {r K : ℝ} (hr : 0 < r) (hk : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ f : ℝ[X], f.natDegree ≤ N →
      ∀ S : Finset ℕ, S.card = N+1 → ∀ u : ℕ → ℝ,
      (∀ s ∈ S, |u s| ≤ 3*Y) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → r ≤ |u s-u t|) →
      (∀ s ∈ S, |f.eval (u s)| ≤ K) →
      ∀ j : ℕ, |f.coeff j| ≤ B*Y^N := by
  induction N generalizing K with
  | zero =>
    refine ⟨K,hk,?_⟩
    intro Y hy f hf S hs u _ _ hb j
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
    have h := hb a ha
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)] at h ⊢
    rw [eval_C] at h
    rw [coeff_C,pow_zero,mul_one]
    split
    · exact h
    simpa using hk
  | succ N ih =>
    obtain ⟨B,hB,ih⟩ := ih (K:=2*K/r) (by positivity)
    refine ⟨4*B+K,by positivity,?_⟩
    intro Y hy f hf S hs u hu hsep hb j
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨g,hg⟩ := X_sub_C_dvd_sub_C_eval (p:=f) (a:=u a)
    have hd : g.natDegree ≤ N := by
      by_cases hz : g = 0
      · simp [hz]
      have hd' := natDegree_sub_le f (C (f.eval (u a)))
      rw [hg,natDegree_mul (X_sub_C_ne_zero _) hz,natDegree_X_sub_C,natDegree_C] at hd'
      omega
    have hsm := erase_subset a S
    have hval : ∀ t ∈ S.erase a, |g.eval (u t)| ≤ 2*K/r := by
      intro t ht
      obtain ⟨hn,ht⟩ := mem_erase.mp ht
      have he : f.eval (u t)-f.eval (u a) = (u t-u a)*g.eval (u t) := by
        simpa using congrArg (eval (u t)) hg
      rw [le_div_iff₀' hr]
      apply (mul_le_mul_of_nonneg_right (hsep t ht a ha hn) (abs_nonneg _)).trans
      rw [← abs_mul,← he,two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb t ht) (hb a ha))
    have hgc := ih Y hy g hd (S.erase a) (by rw [card_erase_of_mem ha,hs]; omega)
      u (fun t ht => hu t (hsm ht)) (fun t ht s hs => hsep t (hsm ht) s (hsm hs)) hval
    have hy0 : 0 < Y := zero_lt_one.trans_le hy
    have hx : |(X*g).coeff j| ≤ B*Y^N := by
      cases j with
      | zero => rw [coeff_X_mul_zero,abs_zero]; positivity
      | succ j => rw [coeff_X_mul]; exact hgc j
    have hc : |(C (f.eval (u a))).coeff j| ≤ K := by
      rw [coeff_C]
      split
      · exact hb a ha
      simpa using hk
    have hid := sub_eq_iff_eq_add.mp hg
    rw [hid,sub_mul,coeff_add,coeff_sub,coeff_C_mul]
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_sub _ _).trans (add_le_add hx
      (show |u a*g.coeff j| ≤ 3*Y*(B*Y^N) by
        rw [abs_mul]
        exact mul_le_mul (hu a ha) (hgc j) (abs_nonneg _) (by positivity)))) hc).trans
    have h₁ : B*Y^N ≤ B*Y^(N+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (Nat.le_succ _)) hB
    have h₂ : K ≤ K*Y^(N+1) := le_mul_of_one_le_right hk (one_le_pow₀ hy)
    rw [pow_succ] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

/-- Sample at the N+1 points x+t/(N+1), with 0 ≤ t ≤ N. -/
theorem interval_coeff (N : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ x : ℝ, |x| ≤ 2*Y →
      ∀ f : ℝ[X], f.natDegree ≤ N → (∀ t : ℝ, |t-x| ≤ 1 → |f.eval t| ≤ K) →
      ∀ j : ℕ, |f.coeff j| ≤ B*Y^N := by
  let d := (N:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨B,hB,h⟩ := interpolation_coeff N (show 0 < 1/d by positivity) hk
  refine ⟨B,hB,?_⟩
  intro Y hy x hx f hf hb
  let u (t : ℕ) := x+(t:ℝ)/d
  have hu (t : ℕ) (ht : t ∈ range (N+1)) : |(t:ℝ)/d| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)/d),div_le_iff₀ hd,one_mul]
    unfold d
    exact_mod_cast (mem_range.mp ht).le
  refine h Y hy f hf (range (N+1)) (card_range _) u ?_ ?_ ?_
  · intro t ht
    apply (abs_add_le _ _).trans
    linarith only [hy,hx,hu t ht]
  · intro s _ t _ hst
    have hh : (s:ℤ)-t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hst)
    have he : 1 ≤ |(s:ℝ)-t| := by exact_mod_cast Int.one_le_abs hh
    unfold u
    rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right he hd.le
  intro t ht
  apply hb
  unfold u
  rw [add_sub_cancel_left]
  exact hu t ht

/-- Undo the dilation of the variable, keeping the order-j saving. -/
theorem undilate_coeff (f : ℝ[X]) {W q R H K : ℝ} {j : ℕ}
    (hR : 0 < R) (hW : R ≤ W) (hq : 0 < q)
    (hc : |(f.comp (C (W/q)*X)).coeff j| ≤ H) (hk : q^j ≤ K) :
    |f.coeff j| ≤ H*K/R^j := by
  have hw := hR.trans_le hW
  rw [coeff_dilate,abs_mul,abs_of_pos (show 0 < (W/q)^j by positivity)] at hc
  have hh : 0 ≤ H := le_trans (by positivity) hc
  have hmul := mul_le_mul hc hk (by positivity) hh
  rw [div_pow,mul_right_comm,div_mul_cancel₀ _ (by positivity)] at hmul
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hW j) (abs_nonneg _)).trans hmul

variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {E : ℕ → Finset I} {δ : ℝ}

/-- Bounded original left errors give controlled coefficient fields
after the lift. The dilation reduces the original window to a unit
window around the source vertex. -/
theorem window (A : M.Sequence I) (hE : Many A E δ) {a : Field I} {N : ℕ}
    (hl : Level E N a) {R : ℕ → ℕ} {W : ℕ → ℝ}
    (hr : ∀ᶠ i in atTop, 0 < R i ∧ (R i:ℝ) ≤ W i)
    (hb : ∀ᶠ i in atTop, ∀ e ∈ E i, ∀ t : ℝ,
      |(A.D i).q e*t/W i-(A.D i).src e| ≤ 1 → |(a i e).eval t| ≤ A.ε) :
    Controlled A.Y R E a := by
  intro j
  obtain ⟨B,_,hi⟩ := interval_coeff N A.ep
  obtain ⟨b,hb'⟩ := hE.label_power (R:=R) (fun i => (A.D i).q) j
    (fun i e he => ((A.sites i).labels e he).2)
  refine ⟨1+N+b,?_⟩
  filter_upwards [hE.2,hl,hr,hb,hb',A.grows.eventually (eventually_ge_atTop 1),
    A.grows.eventually (eventually_ge_atTop B)] with i hE' hl' hr' h hq' hy hB e he
  have hem := hE'.1 he
  have hmem := ((A.sites i).labels e hem).2
  have hq : 0 < ((A.D i).q e:ℝ) := Nat.cast_pos.mpr ((A.sites i).primes _ hmem).pos
  have hR : 0 < (R i:ℝ) := Nat.cast_pos.mpr hr'.1
  have hW := hR.trans_le hr'.2
  have hx := (A.sites i).window.range _ ((A.D i).inside e hem).1
  have hx' := (abs_of_nonneg hx.1).le.trans hx.2
  have hqj := hq' e he
  rw [pow_zero,div_one,abs_of_pos (pow_pos hq j)] at hqj
  rw [pow_add]
  apply undilate_coeff (a i e) hR hr'.2 hq _ hqj
  have hd := degree_dilate (hl' e he) (W i/(A.D i).q e)
  rw [pow_add,pow_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right hB (pow_nonneg (Nat.cast_nonneg _) N))
  refine hi _ hy _ hx' _ hd ?_ j
  intro t ht
  rw [eval_comp,eval_mul,eval_C,eval_X]
  apply h e he
  rw [← mul_assoc,mul_div_cancel₀ _ hq.ne',mul_div_cancel_left₀ _ hW.ne']
  exact ht

end
end Liouville.Coeff
