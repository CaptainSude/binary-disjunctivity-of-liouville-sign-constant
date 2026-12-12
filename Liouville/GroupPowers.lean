import Liouville.GroupExponential
namespace Liouville
open Filter Topology Finset Residues Windows
noncomputable section
namespace Residues

def powerCost (q : ℕ) :=
  (Real.log 2/2)⁻¹^q * (q.factorial:ℝ) *
    (5*Real.exp ((Real.exp 1-1)*(Real.log 2+1)))

theorem group_powers (hm : MertensInput) {a : ℝ} (ha : 0 < a) (q : ℕ) :
    ∀ᶠ x in atTop, ∀ s : Finset (Band a x), ∀ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) →
      meanOn x (fun t => |groupLift s g t|^q) ≤ powerCost q := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop 2,(bandMass_limit hm ha).eventually
    (lt_mem_nhds (half_lt_self hp)),(bandMass_limit hm ha).eventually
    (gt_mem_nhds (lt_add_one _))] with x hx hlo hhi
  intro s g hg
  have hb : groupMass s ≤ Real.log 2+1 := by
    apply le_trans _ hhi.le
    change (∑ i ∈ s, 1/(i.val:ℝ)) ≤ ∑ i : Band a x, 1/(i.val:ℝ)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have he := exponential_group hx s hg
  have hm' : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have hc : 0 ≤ Real.exp 1-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one)
  have hmpos := (half_pos hp).trans hlo
  unfold powerCost
  apply le_trans _ (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hc)) (by norm_num))) (by positivity))
  rw [← mean_mul]
  apply mean_mono hm'
  intro t _
  rw [groupLift,abs_mul,abs_neg,abs_inv,abs_of_pos hmpos,mul_pow,mul_assoc]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) (le_of_lt
    (inv_lt_inv₀ hmpos (half_pos hp) |>.mpr hlo)) q) _ (by positivity) (by positivity)
  exact (div_le_iff₀' (by positivity : (0:ℝ) < q.factorial)).mp
    (Real.pow_div_factorial_le_exp _ (abs_nonneg _) q)

end Residues

namespace Generated.Basis
variable (B : Basis) (hm : MertensInput) (d : ℕ → ℕ)

theorem part_powers (i m p K : ℕ) (j : Fin (K+1)) :
    ∀ᶠ n in (along : Filter ℕ), B.moment p (B.part hm d i m (Nat.succ_pos K) j) n ≤
      powerCost (2*p+2) := by
  have h := (B.data.grows.eventually (group_powers hm B.pos (2*p+2))).filter_mono
    (show (along : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
  filter_upwards [h] with n hn
  exact hn (bin (colours B.a (Nat.succ_pos K) (B.data.W.X n)) j)
    (B.data.v (B.generator d i m) n) (B.data.bounded _ (B.generator_mem d i m) n)

end Generated.Basis
end
end Liouville
