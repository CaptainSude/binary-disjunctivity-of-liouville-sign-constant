import Liouville.GroupBound
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

def groupLift {a : ℝ} {x : ℕ} (s : Finset (Band a x)) (g : ℕ → ℝ) (t : ℕ) :=
  -(bandMass a x)⁻¹ * groupSum s g t

theorem group_limit (hm : MertensInput) {a : ℝ} (ha : 0 < a) (hu : 8*a < 1)
    {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) {K : ℕ} (hk : 0 < K)
    (s : ∀ n, Finset (Band a (X n)))
    (hs : Tendsto (fun n => groupMass (s n)) atTop (𝓝 (Real.log 2/K)))
    {g : ℕ → ℕ → ℝ} (hg : ∀ n t, |g n t| ≤ 1)
    {b d : ℝ} (hb : Tendsto (fun n => meanOn (X n) (fun t => g n t^2)) atTop (𝓝 b))
    (hd : Tendsto (fun n => meanOn (X n) (fun t => (groupLift (s n) (g n) t)^2)) atTop (𝓝 d)) :
    d*K ≤ b / Real.log 2 + 1/K := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have ht := (size_over_mass hu).comp hx
  have h := ((((bandMass_limit hm ha).comp hx).inv₀ hp.ne').pow 2).mul
    ((hs.mul (hb.add (ht.const_mul 2))).add ((hs.pow 2).mul ((ht.const_mul 4).const_add 1)))
  have hle := le_of_tendsto_of_tendsto hd h (by
    filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
    simp only [groupLift,mul_pow,neg_sq,mean_mul,Function.comp_apply]
    exact mul_le_mul_of_nonneg_left (group_square_bound (s n) hn (hg n)) (sq_nonneg _))
  apply (mul_le_mul_of_nonneg_right hle hk'.le).trans_eq
  field_simp
  ring

end
end Liouville.Residues
