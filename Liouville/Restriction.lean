import Liouville.Realization
namespace Liouville.Residues
open Finset
noncomputable section

def pair (X Y : ℕ) (v f : ℕ → ℝ) :=
  weightedSum X Y (fun n => v n * f n) / mass X Y

def dilate (p : ℕ) (f : ℕ → ℝ) := fun n => f (p*n)

theorem pair_sub (X Y : ℕ) (v c f : ℕ → ℝ) :
    pair X Y (v-c) f = pair X Y v f - pair X Y c f := by
  simp only [pair,weightedSum,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib,sub_div]

theorem pair_add (X Y : ℕ) (v c f : ℕ → ℝ) :
    pair X Y (v+c) f = pair X Y v f + pair X Y c f := by
  simp only [pair,weightedSum,Pi.add_apply,add_mul,mul_add,sum_add_distrib,add_div]

/-- Weighted Young inequality in the harmonic window. -/
theorem pair_bound {X Y : ℕ} (hm : 0 < mass X Y) {t : ℝ} (ht : 0 < t)
    (v f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    2*t*|pair X Y v f| ≤ weightedSum X Y (fun k => v k ^ 2) / mass X Y + t^2 := by
  unfold pair
  rw [abs_div,abs_of_pos hm,← mul_div_assoc,div_add' _ _ _ hm.ne',mul_comm (t^2) (mass X Y),div_le_div_iff_of_pos_right hm]
  unfold weightedSum mass
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 2*t)).trans ?_
  rw [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/((i:ℝ)+1)),abs_mul]
  have h : 2*t*(|v (i+1)| * |f (i+1)|) ≤ v (i+1)^2 + t^2 := by
    have he := mul_le_of_le_one_right (abs_nonneg (v (i+1))) (hf (i+1))
    nlinarith [sq_abs (v (i+1)),sq_nonneg (|v (i+1)|-t)]
  rw [mul_left_comm (2*t),← mul_add]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {I : Type} [Fintype I] {p : I → ℕ}

/-- Select using one weighted sum. The same index controls all three errors. -/
theorem select_index
    (e u : I → ℝ) (he : ∀ i, 0 ≤ e i) (hu : ∀ i, 0 ≤ u i)
    {δ : ℝ} (hd : 0 < δ)
    (energy : (∑ i, 1/(p i:ℝ) * e i) < reciprocal p * δ^2)
    (variation : (∑ i, 1/(p i:ℝ) * u i) ≤ reciprocal p * (δ/4)) :
    ∃ i, e i ≤ 2*δ^2 ∧ u i ≤ δ/2 := by
  by_contra! h
  have hh (i : I) : 2*δ^2 ≤ e i + 4*δ*u i := by
    by_cases hi : e i ≤ 2*δ^2
    · nlinarith [h i hi,he i]
    · nlinarith [hu i]
  have hs := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (hh i) (show 0 ≤ 1/(p i:ℝ) by positivity))
  simp only [mul_add,← sum_mul,sum_add_distrib] at hs
  have ht : (∑ i, 1/(p i:ℝ) * (4*δ*u i)) = 4*δ*(∑ i, 1/(p i:ℝ)*u i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [ht] at hs
  unfold reciprocal at *
  linarith [mul_le_mul_of_nonneg_left variation (show 0 ≤ 4*δ by positivity)]

def variation (X Y : ℕ) (c f : ℕ → ℝ) (r : ℕ) (U : ℕ → ℝ) (q : ℕ) :=
  |pair X Y (dilate q c) (dilate (r*q) f) - pair X Y c (dilate r f)| +
  |U (r*q) - U r|

theorem restrict_once {X Y : ℕ} (hm : 0 < mass X Y) (hz : 0 < reciprocal p)
    {δ : ℝ} (hd : 0 < δ) (v c f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1)
    (r : ℕ) (U : ℕ → ℝ)
    (near : weightedSum X Y (fun k => (v k - c k)^2) / mass X Y < δ^2)
    (far : jointMean p X Y (fun k l => (v k + c l)^2) < δ^2)
    (change : (∑ i, 1/(p i:ℝ) * variation X Y c f r U (p i)) ≤ reciprocal p * (δ/4)) :
    ∃ i, U (r*p i) ≤ U r + δ ∧
      |pair X Y v (dilate r f)| ≤ |pair X Y v (dilate (r*p i) f)| + 3*δ := by
  let e := fun i => weightedSum X Y (fun k => (v k + c (p i*k))^2) / mass X Y
  have he (i : I) : 0 ≤ e i :=
    div_nonneg (sum_nonneg fun k _ => by positivity) hm.le
  have hsum : (∑ i, 1/(p i:ℝ)*e i) < reciprocal p*δ^2 := by
    unfold e
    simp_rw [← mul_div_assoc,← sum_div]
    apply (div_lt_iff₀ hm).mpr
    unfold jointMean at far
    linarith [(div_lt_iff₀ (mul_pos hz hm)).mp far]
  obtain ⟨i,hi,hu⟩ := select_index e (fun i => variation X Y c f r U (p i)) he
    (fun i => add_nonneg (abs_nonneg _) (abs_nonneg _)) hd hsum change
  unfold variation at hu
  refine ⟨i,by linarith [le_abs_self (U (r*p i)-U r), abs_nonneg (pair X Y (dilate (p i) c) (dilate (r*p i) f) - pair X Y c (dilate r f))],?_⟩
  have h₁ := pair_bound hm hd (v-c) (dilate r f) (fun k => hf _)
  rw [pair_sub] at h₁
  have h₂ := pair_bound hm hd (v+dilate (p i) c) (dilate (r*p i) f) (fun k => hf _)
  rw [pair_add] at h₂
  have ha : |pair X Y v (dilate r f) - pair X Y c (dilate r f)| ≤ δ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*δ)
    simp only [Pi.sub_apply] at h₁
    linarith
  have hb : |pair X Y v (dilate (r*p i) f) +
      pair X Y (dilate (p i) c) (dilate (r*p i) f)| ≤ 3*δ/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*δ)
    simp only [Pi.add_apply,dilate] at h₂
    unfold e at hi
    linarith
  have hc : |pair X Y (dilate (p i) c) (dilate (r*p i) f) -
      pair X Y c (dilate r f)| ≤ δ/2 := by linarith [abs_nonneg (U (r*p i)-U r)]
  have hh := abs_le.mp (le_refl |pair X Y v (dilate (r*p i) f)|)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,
    (abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2,hh.1,hh.2]
end
end Liouville.Residues
