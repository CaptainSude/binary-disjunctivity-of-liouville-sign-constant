import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rare-count argument. An invariant closed convex set replaces Cesàro convergence. -/
namespace Liouville
open Filter
open scoped RealInnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A norm-decreasing map that preserves a nonempty closed convex set
fixes the point of that set nearest the origin. No linearity is required. -/
theorem minimum_fixed {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (U : H → H) (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    (hstable : ∀ x ∈ K, U x ∈ K) : ∃ v ∈ K, U v = v := by
  obtain ⟨v, hv, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  refine ⟨v, hv, ?_⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hmin (U v) (hstable v hv)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  have he : ‖v - U v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real]
    nlinarith [hU v, norm_nonneg (U v)]
  have : ‖v - U v‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

/-- The j-th count functional is the limiting sign correlation on N=j. -/
def persistent (L : ℕ → H →ₗ[ℝ] ℝ) (m : ℝ) : Set H :=
  {x | ∀ b < m, ∀ᶠ j in atTop, b ≤ L j x}

omit [CompleteSpace H] in
theorem persistent_convex (L : ℕ → H →ₗ[ℝ] ℝ) (m : ℝ) :
    Convex ℝ (persistent L m) := by
  intro x hx y hy a b ha hb hab c hc
  filter_upwards [hx c hc, hy c hc] with j hj hk
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc
    c = a*c + b*c := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hj ha) (mul_le_mul_of_nonneg_left hk hb)

omit [CompleteSpace H] in
theorem persistent_closed (L : ℕ → H →ₗ[ℝ] ℝ)
    (hL : ∀ j x, |L j x| ≤ ‖x‖) (m : ℝ) : IsClosed (persistent L m) := by
  apply isClosed_of_closure_subset
  intro x hx b hb
  obtain ⟨c, hbc, hcm⟩ := exists_between hb
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx (c-b) (sub_pos.mpr hbc)
  rw [dist_eq_norm] at hd
  filter_upwards [hy c hcm] with j hj
  have h := (abs_le.mp (hL j (x-y))).1
  rw [map_sub] at h
  linarith

omit [CompleteSpace H] in
/-- The loss of energy at count j is O(1/j), with no dependence on its probability. -/
theorem persistent_step (L : ℕ → H →ₗ[ℝ] ℝ) (U : H → H)
    (step : ∀ x (j : ℕ), 1 ≤ j →
      (L (j+1) (U x) - L j x)^2 * ((j:ℝ)+1) ≤ ‖x‖^2)
    {m : ℝ} {x : H} (hx : x ∈ persistent L m) : U x ∈ persistent L m := by
  intro b hb
  obtain ⟨c,hbc,hcm⟩ := exists_between hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx c hcm)
  obtain ⟨R,hR⟩ := exists_nat_gt (‖x‖^2 / (c-b)^2)
  refine eventually_atTop.2 ⟨N+R+2, ?_⟩
  rintro (_|j) hj
  · omega
  have lower := hN j (by omega)
  have large : ‖x‖^2 < ((j:ℝ)+1)*(c-b)^2 := by
    apply (div_lt_iff₀ (pow_pos (sub_pos.mpr hbc) 2)).mp
    exact lt_of_lt_of_le hR (by exact_mod_cast (show R ≤ j+1 by omega))
  by_contra! bad
  have sq : (c-b)^2 ≤ (L (j+1) (U x) - L j x)^2 := by
    nlinarith [show 0 < c-b by linarith]
  have h := mul_le_mul_of_nonneg_right sq (show 0 ≤ (j:ℝ)+1 by positivity)
  linarith [step x j (by omega)]

/-- The conclusion of the fixed-vector argument in Section 5.
All analytical input is stated explicitly, including the shift and defect bounds. -/
theorem positive_fixed_in (D : Set H) (closed : IsClosed D) (conv : Convex ℝ D)
    (L : ℕ → H →ₗ[ℝ] ℝ) (U : H → H)
    (hL : ∀ j x, |L j x| ≤ ‖x‖)
    (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    (step : ∀ x (j : ℕ), 1 ≤ j →
      (L (j+1) (U x) - L j x)^2 * ((j:ℝ)+1) ≤ ‖x‖^2)
    (pres : ∀ x ∈ D, U x ∈ D)
    (defect : ∀ x j, (L (j+1) x - L j x)^2 ≤ 2 * ‖x‖^2 - 2 * ⟪U x, x⟫)
    {m : ℝ} (seed : ∃ g ∈ D, ∀ j, m ≤ L j g) :
    ∃ v ∈ D, U v = v ∧ ∀ j, m ≤ L j v := by
  obtain ⟨g,hd,hg⟩ := seed
  have hne : (D ∩ persistent L m).Nonempty :=
    ⟨g, hd, fun b hb => Eventually.of_forall fun j => hb.le.trans (hg j)⟩
  obtain ⟨v,⟨hD,hv⟩,hfix⟩ := minimum_fixed hne (closed.inter (persistent_closed L hL m))
    (conv.inter (persistent_convex L m)) U hU
    (fun x hx => ⟨pres x hx.1, persistent_step L U step hx.2⟩)
  have const (j : ℕ) : L j v = L 0 v := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have he := defect v j
      rw [hfix, real_inner_self_eq_norm_sq] at he
      exact Eq.trans (show L (j+1) v = L j v by nlinarith) ih
  refine ⟨v, hD, hfix, fun j => ?_⟩
  by_contra! bad
  obtain ⟨b,hb,hbm⟩ := exists_between bad
  obtain ⟨n, hn⟩ := (hv b hbm).exists
  rw [const] at hn hb
  exact (not_lt.mpr hn) hb

end
end Liouville
