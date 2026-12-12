import Liouville.Subgrid
import Liouville.Restriction

namespace Liouville.Residues
open Finset
noncomputable section

/-- Stop on crossing T. Each multiplier lies between Q and M. -/
theorem reach {Q M T : ℕ} 
    {δ : ℝ} (hd : 0 ≤ δ) (U A : ℕ → ℝ)
    (step : ∀ r, 1 ≤ r → r < T → ∃ q, Q ≤ q ∧ 1 ≤ q ∧ q ≤ M ∧
      U (r*q) ≤ U r + δ ∧ A r ≤ A (r*q) + 3*δ)
    (k r : ℕ) (hr : 1 ≤ r) (upper : r ≤ T*M) (fuel : T ≤ r*Q^k) :
    ∃ s, T ≤ s ∧ s ≤ T*M ∧ U s ≤ U r + k*δ ∧ A r ≤ A s + k*(3*δ) := by
  induction k generalizing r with
  | zero =>
    simp only [pow_zero,mul_one] at fuel
    exact ⟨r,fuel,upper,by simp,by simp⟩
  | succ k ih =>
    by_cases h : T ≤ r
    · exact ⟨r,h,upper,le_add_of_nonneg_right (by positivity),
        le_add_of_nonneg_right (by positivity)⟩
    obtain ⟨q,hq,hq1,hqM,hu,ha⟩ := step r hr (by omega)
    have hf : T ≤ r*q*Q^k := by
      rw [pow_succ',← Nat.mul_assoc] at fuel
      exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq))
    obtain ⟨s,hs,hsm,hu',ha'⟩ := ih (r*q) (by exact Nat.mul_pos hr hq1)
      (Nat.mul_le_mul (by omega) hqM) hf
    refine ⟨s,hs,hsm,?_,?_⟩ <;> rw [Nat.cast_succ] <;> linarith

variable {I : Type} [Fintype I] {p : I → ℕ}

/-- The test is evaluated on the original window after restriction to
multiples of r and reindexing. U is its local uniformity statistic. -/
structure Grid (p : I → ℕ) (X Y k : ℕ) (v c z : ℕ → ℝ) (start u loss δ ε C : ℝ) where
  f : ℕ → ℝ
  bounded : ∀ n, |f n| ≤ 1
  U : ℕ → ℝ
  Q : ℕ
  M : ℕ
  T : ℕ
  lower : ∀ i, Q ≤ p i
  upper : ∀ i, p i ≤ M
  positive : 1 ≤ M
  cutoff : 1 ≤ T
  length : T ≤ Q^k
  first : start ≤ |pair X Y v (dilate 1 f)| + loss
  size : U 1 ≤ u + loss
  nonneg : ∀ r, 0 ≤ U r
  exponent : ℕ
  correlations : ∀ r, 1 ≤ r → r < T →
    Subgrid.Comparison p (fun i => 1/(p i:ℝ))
      (fun i => |pair X Y (dilate (p i) c) (dilate (r*p i) f) - pair X Y c (dilate r f)|)
      (reciprocal p * (δ/12))
  cubes : ∀ r, 1 ≤ r → r < T →
    Subgrid.Comparison p (fun i => 1/(p i:ℝ))
      (fun i => |U (r*p i)^(exponent+1) - U r^(exponent+1)|)
      (reciprocal p * (δ/12)^(exponent+1))
  bottom : ∀ s, T ≤ s → s ≤ T*M → |pair X Y z (dilate s f)| ≤ ε + C*U s

theorem Grid.subgrid {X Y k : ℕ} {v c z : ℕ → ℝ} {start u loss δ ε C : ℝ}
    (G : Grid p X Y k v c z start u loss δ ε C) (hd : 0 < δ)
    (r : ℕ) (hr : 1 ≤ r) (ht : r < G.T) :
    (∑ i, 1/(p i:ℝ)*variation X Y c G.f r G.U (p i)) ≤ reciprocal p * (δ/4) := by
  have hw (i : I) : 0 ≤ 1/(p i:ℝ) := by positivity
  have h₁ := (G.correlations r hr ht).estimate hw
  have h₂ := Subgrid.mean_root (x := fun i => G.U (r*p i)) (y := fun _ => G.U r)
    hw (fun _ => G.nonneg _) (fun _ => G.nonneg _) (by positivity : 0 < δ/12)
    G.exponent ((G.cubes r hr ht).estimate hw)
  unfold reciprocal at *
  unfold variation
  simp only [mul_add,sum_add_distrib]
  linarith

theorem Grid.estimate {X Y k : ℕ} {v c z : ℕ → ℝ} {start u loss δ ε C : ℝ}
    (G : Grid p X Y k v c z start u loss δ ε C)
    (hp : ∀ i, 0 < p i) (hm : 0 < mass X Y) (hz : 0 < reciprocal p)
    (hd : 0 < δ) (hc : 0 ≤ C)
    (he : 0 < ε)
    (fixed : weightedSum X Y (fun n => (v n - z n)^2) / mass X Y < ε^2)
    (near : weightedSum X Y (fun n => (v n - c n)^2) / mass X Y < δ^2)
    (far : jointMean p X Y (fun n l => (v n + c l)^2) < δ^2) :
    start ≤ 2*ε + C*(u+loss+k*δ) + loss + k*(3*δ) := by
  let A := fun r => |pair X Y v (dilate r G.f)|
  have step (r : ℕ) (hr : 1 ≤ r) (ht : r < G.T) :
      ∃ q, G.Q ≤ q ∧ 1 ≤ q ∧ q ≤ G.M ∧ G.U (r*q) ≤ G.U r + δ ∧
        A r ≤ A (r*q) + 3*δ := by
    obtain ⟨i,hi,h⟩ := restrict_once hm hz hd v c G.f G.bounded r G.U near far
      (G.subgrid hd r hr ht)
    exact ⟨p i,G.lower i,hp i,G.upper i,hi,h⟩
  obtain ⟨s,hs,hs',hu,ha⟩ := reach hd.le G.U A step k 1 le_rfl
    (Nat.mul_pos G.cutoff G.positive) (by simpa using G.length)
  have hscale := mul_le_mul_of_nonneg_left (hu.trans (add_le_add_right G.size _)) hc
  unfold A at ha
  have hpair := pair_bound hm he (v-z) (dilate s G.f) (fun n => G.bounded _)
  rw [pair_sub] at hpair
  simp only [Pi.sub_apply] at hpair
  have ha' : |pair X Y v (dilate s G.f) - pair X Y z (dilate s G.f)| ≤ ε := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*ε)
    linarith
  linarith [G.first,G.bottom s hs hs',abs_sub_abs_le_abs_sub
    (pair X Y v (dilate s G.f)) (pair X Y z (dilate s G.f))]
end
end Liouville.Residues
