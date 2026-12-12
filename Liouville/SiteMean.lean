import Liouville.DrawRows
namespace Liouville.Residues.Cyclic
open Finset Filter Topology
noncomputable section

variable {k m x : ℕ} {wt : Fin m → ℝ} {site : Fin m → Fin k → ℕ} {δ : ℝ}

theorem site_error (P : ProgressionLaw x wt site δ) (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    |∑ r, wt r * (∑ i, f (site r i)) - k*meanOn x f| ≤ δ := by
  have h (t : Fin P.steps) :
      |meanOn x (fun n => ∑ i : Fin k, f (n+i.val*P.q t)) - k*meanOn x f| ≤ δ := by
    rw [mean_sum_fin x k (fun i n => f (n+i.val*P.q t))]
    have he : k*meanOn x f = ∑ _ : Fin k, meanOn x f := by simp
    rw [he,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold meanOn
    simp only [← sub_div,abs_div,abs_of_pos P.positive,← sum_div]
    rw [div_le_iff₀ P.positive,mul_comm δ]
    exact (sum_le_sum fun i _ => shift_bound f hf x (x^2) (i.val*P.q t)).trans (P.budget t)
  rw [P.law (fun z => ∑ i, f (z i))]
  have eq (c : ℝ) : c = ∑ t, P.prob t * c := by rw [← sum_mul,P.total,one_mul]
  rw [eq (k*meanOn x f),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) (eq δ).symm.le)
  intro t _
  rw [← mul_sub,abs_mul,abs_of_nonneg (P.nn t)]
  exact mul_le_mul_of_nonneg_left (h t) (P.nn t)

variable {X P : ℕ → ℕ} {w : Fin k → Bit} {W : ℕ} {S : ℕ → TileSample k}
    {sites : ∀ n, Fin (S n).size → Fin k → ℕ} {ε : ℝ}

theorem sampled_limit (hx : Tendsto X atTop atTop) (hg : GoodPath w ε P)
    (hk : 0 < k) (hw : 0 < W)
    (law : ∀ᶠ n in atTop, SampleLaw (X n) (P (X n)) W (S n) (sites n))
    (f : ℕ → ℕ → ℝ) (hf : ∀ n j, |f n j| ≤ 1) :
    Tendsto (fun n => (∑ r, (S n).wt r * (∑ i, f n (sites n r i))) -
      k*meanOn (X n) (f n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η he
  have hs := good_shift hg (show 0 < η/2/((k*k:ℕ):ℝ) by positivity)
  filter_upwards [law,hx.eventually hs,hx.eventually (eventually_ge_atTop 2),
    (hg.grows.comp hx).eventually (eventually_ge_atTop W)] with n hl hh hn hm
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < ((k*k:ℕ):ℝ))] at hh
  rw [Real.dist_eq,sub_zero]
  exact (site_error (hl.progression hn hw hm hh).some (f n) (hf n)).trans_lt (by linarith)

def balanced (x T : ℕ) (A G : ℕ → ℝ) := ∀ j (φ : ℝ → ℝ),
  ∑ a ∈ range T, φ (onTile G x T j a) * (onTile A x T j a - onTile G x T j a) = 0

theorem balanced_limit {B : ℕ} (hb : 0 < B) (hx : Tendsto X atTop atTop)
    (hg : GoodPath w ε P) (f : ℕ → ℕ → ℝ) (hf : ∀ n j, |f n j| ≤ 1)
    (hz : ∀ᶠ n in atTop, ∀ j, ∑ a ∈ range (B*P (X n)),
      f n (X n+1+B*P (X n)*j+a) = 0) :
    Tendsto (fun n => meanOn (X n) (f n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η he
  have h := good_shift hg (show 0 < η/(B:ℝ) by positivity)
  filter_upwards [hz,hx.eventually h,hx.eventually (eventually_ge_atTop 2),
    (hg.grows.comp hx).eventually (eventually_ge_atTop 1)] with n hn hs hX hp
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (B:ℝ))] at hs
  have ht : 1/((X n:ℝ)+1)*((B*P (X n):ℕ):ℝ) ≤ mass (X n) (X n^2)*(η/2) := by
    push_cast at hs ⊢
    linarith [mul_nonneg (show 0 ≤ mass (X n) (X n^2) by linarith [harm_lower hX]) he.le]
  have pos : 0 < B*P (X n) := Nat.mul_pos hb hp
  have h1 := tile_harmonic hX pos (le_refl (0:ℝ)) (fun j => (abs_le.mp (hf n j)).2)
    (fun j => by rw [hn j,mul_zero]) ht
  have h2 := tile_harmonic hX pos (le_refl (0:ℝ)) (f := fun j => -f n j)
    (fun j => by linarith [(abs_le.mp (hf n j)).1])
    (fun j => by rw [sum_neg_distrib,hn j,mul_zero,neg_zero]) ht
  have eq : meanOn (X n) (fun j => -f n j) = -meanOn (X n) (f n) := by
    simp [meanOn,weightedSum,mul_neg,sum_neg_distrib,neg_div]
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

end
end Liouville.Residues.Cyclic
