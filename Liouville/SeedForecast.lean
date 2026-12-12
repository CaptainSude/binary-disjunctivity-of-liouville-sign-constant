import Liouville.EntropyBridge
namespace Liouville
open Filter Topology Residues
noncomputable section

theorem forecast_distance {k x : ℕ} (hk : 0 < k) (hp : 0 < mass x (x^2))
    {D Q : Tape} {g : ℕ → ℝ} (hq : k*diff x Q D ≤ 1/4)
    (hg : meanOn x (fun t => |readTape Q t - g t|) ≤ 1/(2*k)) :
    meanOn x (fun t => |readTape D t - g t|) ≤ 1/k := by
  have h := mean_mono hp (f := fun t => |readTape D t - g t|)
    (g := fun t => |readTape D t - readTape Q t| + |readTape Q t - g t|)
    (fun t _ => abs_sub_le _ _ _)
  rw [mean_add] at h
  have ht : diff x Q D ≤ (1/4)/k := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hq
  rw [← div_div] at hg
  linarith [read_distance hp D Q,show (1:ℝ)/4/k = 1/k/4 by ring,
    show (1:ℝ)/2/k = 1/k/2 by ring]

theorem LowRate.seed_forecast {k j : ℕ} {m corr : ℝ}
    {X B : ℕ → ℕ} {D Q : Marks} {g : ℕ → ℕ → ℝ}
    (h : LowRate X D) (hk : 0 < k) (hv : ExactMarks D) (hx : Tendsto X atTop atTop)
    (hb : Tendsto B atTop atTop)
    (hs : Tendsto (fun n => (B n:ℝ)/((X n:ℝ)+1)) atTop (𝓝 0))
    (hc : Tendsto (fun n => cover (X n) (D n)) atTop (𝓝 m))
    (hg : ∀ n t, |g n t| ≤ 1)
    (hq : ∀ᶠ n in atTop, k*diff (X n) (Q n) (D n) ≤ 1/4)
    (ha : ∀ᶠ n in atTop, meanOn (X n) (fun t => |readTape (Q n) t - g n t|) ≤ 1/(2*k))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, Nonempty (SeedTests (B n) (X n) j (g n) corr ε)) :
    ∀ ε : ℝ, 0 < ε → Nonempty (SeedWindow j m (1/k) corr ε) := by
  intro ε he
  apply h.seed hv hx hb hs he hc hg _ (ht ε he)
  filter_upwards [hq,ha,hx.eventually (eventually_ge_atTop 2)] with n hn hu hX
  exact (forecast_distance hk (by linarith [harm_lower hX]) hn hu).trans
    (le_add_of_nonneg_right he.le)

end
end Liouville
