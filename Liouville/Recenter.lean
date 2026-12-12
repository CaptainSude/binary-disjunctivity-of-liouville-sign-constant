import Liouville.LinearForms
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

structure StepBand (X : ℕ → ℕ) where
  L : ℕ → ℕ
  grows : Tendsto L atTop atTop
  W : ℕ
  pos : 0 < W
  b : ℕ → ℕ
  short : Tendsto (fun n => ((b n + W*L n : ℕ):ℝ)/((X n:ℝ)+1)) atTop (𝓝 0)

variable {X : ℕ → ℕ}

namespace StepBand
variable (D : StepBand X)
def q (n i : ℕ) := D.b n + D.W*i
def avg (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  (∑ i ∈ range (D.L n), meanOn (X n) (fun j => f j (D.q n i))) / D.L n

theorem add (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    D.avg n (fun j q => f j q + g j q) = D.avg n f + D.avg n g := by
  simp only [avg,mean_add,sum_add_distrib,add_div]

theorem sub (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    D.avg n (fun j q => f j q - g j q) = D.avg n f - D.avg n g := by
  simp only [avg,mean_sub,sum_sub_distrib,sub_div]

theorem scale (n : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    D.avg n (fun j q => c * f j q) = c * D.avg n f := by
  simp only [avg,mean_mul,← mul_sum,mul_div_assoc]

theorem shift (hx : Tendsto X atTop atTop) (a : ℕ)
    (f : ℕ → ℕ → ℕ → ℝ) (hf : ∀ n j q, |f n j q| ≤ 1) :
    Tendsto (fun n => D.avg n (fun j q => f n (j+a*q) q) - D.avg n (f n)) atTop (𝓝 0) := by
  have ht := D.short.const_mul (4*(a:ℝ))
  rw [mul_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hx.eventually (eventually_ge_atTop 2),D.grows.eventually
    (eventually_ge_atTop 1),(tendsto_order.mp ht).2 _ he] with n hn hl h
  rw [Real.dist_eq,sub_zero]
  unfold avg
  have hp : 0 < (D.L n:ℝ) := by exact_mod_cast hl
  rw [← sub_div,abs_div,abs_of_pos hp,← sum_sub_distrib]
  refine lt_of_le_of_lt ?_ h
  apply (div_le_iff₀ hp).mpr
  let b := D.b n + D.W*D.L n
  let c := 4*(a:ℝ)*((b:ℝ)/((X n:ℝ)+1))
  have hm := harm_lower hn
  have hpos : 0 < mass (X n) ((X n)^2) := by linarith
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : c*(D.L n:ℝ) = ∑ _ ∈ range (D.L n), c := by simp [mul_comm]
  refine le_trans ?_ hc.ge
  apply sum_le_sum
  intro i hi
  dsimp only [meanOn]
  rw [← sub_div,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  refine (shift_bound (fun j => f n j (D.q n i)) (fun j => hf _ _ _) _ _ (a*D.q n i)).trans ?_
  have hb : D.q n i ≤ b := Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_range.mp hi).le) _
  have hc0 : 0 ≤ c := by unfold c; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hc0)
  unfold c
  push_cast
  rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc']
  field_simp
  have hh : (D.q n i:ℝ) ≤ b := Nat.cast_le.mpr hb
  nlinarith

end StepBand
namespace RemoteBias
variable {S : StableWindows X} (B : RemoteBias S)

theorem at_site (D : StepBand X) {d : ℕ} (a : ℕ) (v : Fin d → ℕ)
    (hv : ∀ i, v i ≠ a) (f : Fin d → ℕ → ℕ → ℝ) (hf : ∀ i n j, |f i n j| ≤ 1) :
    Tendsto (fun n => D.avg n (fun j q =>
      B.R n (j+a*q) * ∏ i, f i n (j+v i*q))) atTop (𝓝 0) := by
  let u := fun i => (v i:ℤ) - a
  have hu (i) : u i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv i)
  let F := fun n j (q : ℕ) => B.R n j * ∏ i, f i n ((j:ℤ) + u i * q).toNat
  have hb (n j q) : |F n j q| ≤ 1 := by
    apply small_mul (B.bound_R _ _)
    rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hf i n _)
  have he (n j q : ℕ) : F n (j+a*q) q = B.R n (j+a*q) * ∏ i, f i n (j+v i*q) := by
    unfold F
    congr 1
    apply prod_congr rfl
    intro i _
    have eq : ((j+a*q:ℕ):ℤ) + u i*q = ((j+v i*q:ℕ):ℤ) := by
      unfold u
      push_cast
      ring
    rw [eq,Int.toNat_natCast]
  have ht : Tendsto (fun n => D.avg n (F n)) atTop (𝓝 0) := by
    have hh := B.linear_forms D.grows u hu D.pos (fun n => D.b n)
      (fun i n x => f i n x.toNat) (fun i n x => hf _ _ _)
    simpa only [StepBand.avg,StepBand.q,boxMean,intervalAvg,F,Nat.cast_add,Nat.cast_mul] using hh
  have hs := (D.shift S.grow a F hb).add ht
  simpa only [he,sub_add_cancel,add_zero] using hs

end RemoteBias
end
end Liouville.Residues
