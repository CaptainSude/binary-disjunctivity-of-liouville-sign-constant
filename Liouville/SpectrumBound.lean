import Liouville.SpectrumTail
namespace Liouville.Spectrum
open Finset Filter Topology
noncomputable section

structure Profile (a R : ℝ) (f : ℤ → ℂ) : Prop where
  mass : 0 ≤ a
  unit : ∀ k, ‖f k‖ ≤ a
  energy : ∀ S : Finset ℤ, ∑ k ∈ S, ‖f k‖^2 ≤ a
  high : ∀ k ≠ 0, ‖f k‖ ≤ 2*R/den k

structure Envelope (N : ℕ) (K ε : ℝ) (m : ℤ → ℝ) : Prop where
  main : 0 ≤ K
  error : 0 ≤ ε
  low : ∀ k : ℤ, k.natAbs ≤ N → m k ≤ K*decay k+ε
  unit : ∀ k, m k ≤ 1

variable {a b R K ε : ℝ} {N : ℕ} {f g : ℤ → ℂ} {m : ℤ → ℝ}

theorem Profile.cross (hf : Profile a R f) (hg : Profile b R g) (S : Finset ℤ) :
    ∑ k ∈ S, ‖f k‖ * ‖g k‖ ≤ Real.sqrt (a*b) := by
  apply Real.le_sqrt_of_sq_le
  exact (sum_mul_sq_le_sq_mul_sq S (fun k => ‖f k‖) (fun k => ‖g k‖)).trans
    (mul_le_mul (hf.energy S) (hg.energy S) (sum_nonneg fun _ _ => sq_nonneg _) hf.mass)

theorem low_sum (hf : Profile a R f) (hg : Profile b R g) (hm : Envelope N K ε m)
    (S : Finset ℤ) (hs : ∀ k ∈ S, k.natAbs ≤ N) :
    ∑ k ∈ S, m k*(‖f k‖ * ‖g k‖) ≤ 4*K*(a*b)+ε*Real.sqrt (a*b) := by
  have hu (k) (hk : k ∈ S) :
      m k*(‖f k‖ * ‖g k‖) ≤ K*(a*b)*decay k+ε*(‖f k‖ * ‖g k‖) := by
    apply (mul_le_mul_of_nonneg_right (hm.low k (hs k hk)) (by positivity : 0 ≤ ‖f k‖ * ‖g k‖)).trans
    rw [add_mul]
    apply add_le_add_right
    have hd : 0 ≤ decay k := by unfold decay; positivity
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hf.unit k) (hg.unit k)
      (by positivity) hf.mass) (mul_nonneg hm.main hd)).trans (le_of_eq (by ring))
  apply (sum_le_sum hu).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (hf.cross hg S) hm.error)
  have he : ∑ k ∈ S, decay k ≤ 4 := by simpa using series_int S 0 (fun _ _ => Nat.zero_le _)
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg hm.main (mul_nonneg hf.mass hg.mass))).trans
    (le_of_eq (by ring))

theorem high_sum (hf : Profile a R f) (hg : Profile b R g) (hm : Envelope N K ε m)
    (S : Finset ℤ) (hs : ∀ k ∈ S, ¬ k.natAbs ≤ N) :
    ∑ k ∈ S, m k*(‖f k‖ * ‖g k‖) ≤ 16*R^2/((N:ℝ)+1) := by
  have hu (k) (hk : k ∈ S) :
      m k*(‖f k‖ * ‖g k‖) ≤ 4*R^2*decay k := by
    have hn : k ≠ 0 := by have := hs k hk; omega
    apply (mul_le_of_le_one_left (by positivity : 0 ≤ ‖f k‖ * ‖g k‖) (hm.unit k)).trans
    apply (mul_le_mul (hf.high k hn) (hg.high k hn) (norm_nonneg _)
      ((norm_nonneg _).trans (hf.high k hn))).trans
    unfold decay
    exact le_of_eq (by ring)
  apply (sum_le_sum hu).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (series_int S N (fun k hk => (lt_of_not_ge (hs k hk)).le))
    (by positivity : 0 ≤ 4*R^2)).trans (le_of_eq (by ring))

theorem bound (hf : Profile a R f) (hg : Profile b R g) (hm : Envelope N K ε m)
    {u : ℤ → ℂ} {z : ℂ} (hs : HasSum u z) (hu : ∀ k, ‖u k‖ ≤ m k*(‖f k‖ * ‖g k‖)) :
    ‖z‖ ≤ 4*K*(a*b)+ε*Real.sqrt (a*b)+16*R^2/((N:ℝ)+1) := by
  apply le_of_tendsto hs.norm
  filter_upwards with S
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := S) fun k _ => hu k).trans
  rw [← sum_filter_add_sum_filter_not S (fun k => k.natAbs ≤ N)]
  exact add_le_add (low_sum hf hg hm _ (fun _ h => (mem_filter.mp h).2))
    (high_sum hf hg hm _ (fun _ h => (mem_filter.mp h).2))

end
end Liouville.Spectrum
