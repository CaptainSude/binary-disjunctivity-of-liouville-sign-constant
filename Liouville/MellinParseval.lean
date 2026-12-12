import Liouville.MellinIntegral
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

open scoped Classical

theorem parseval {f : Torus → ℂ} (h : MemLp f 2 haarAddCircle) :
    (∫ s, ‖f s‖^2 ∂haarAddCircle) = ∑' k : ℤ, ‖fourierCoeff f k‖^2 := by
  have hc (k : ℤ) : fourierCoeff (h.toLp f) k = fourierCoeff f k := by
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with t ht
    rw [ht]
  have ht := tsum_sq_fourierCoeff (h.toLp f)
  simp only [hc] at ht
  rw [ht]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with t h₁
  rw [h₁]

def atom (X H : ℕ) (u : ℝ) (n : ℕ) (k : ℤ) :=
  {s : Torus | sensed X H u s n}.indicator (fun s => fourier (-k) s)

theorem atom_int (X H : ℕ) (u : ℝ) (n : ℕ) (k : ℤ) :
    Integrable (atom X H u n k) haarAddCircle :=
  ((fourier (-k)).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator (sensed_meas X H u n)

theorem atom_eval (X H : ℕ) (u : ℝ) (n : ℕ) (k : ℤ) :
    (∫ s, atom X H u n k s ∂haarAddCircle) =
      fourier k (-(pos X n : Torus)) * Spectrum.coeff (kernel X H u) k := by
  have hs : {s : Torus | sensed X H u s n} =
      slide (kernel X H u) (-(pos X n : Torus)) := by
    ext s
    simp only [Set.mem_setOf,sensed,slide,sub_eq_add_neg]
  rw [atom,integral_indicator (sensed_meas X H u n),hs]
  exact translated (compact_project 32 isCompact_Icc).measurableSet _ _

theorem transform (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ)
    (X H J : ℕ) (u : ℝ) (k : ℤ) :
    fourierCoeff (signal χ v Q X H J u) k =
      ∑ p ∈ Q, ∑ m ∈ mids X J, (mode χ v p * mode χ v m) *
        (fourier k (-(pos X (p*m) : Torus)) * Spectrum.coeff (kernel X H u) k) := by
  let f := fun p m (s : Torus) => (mode χ v p * mode χ v m) * atom X H u (p*m) k s
  have hf (p m : ℕ) : Integrable (f p m) haarAddCircle := (atom_int _ _ _ _ _).const_mul _
  have he : (fun s => fourier (-k) s • signal χ v Q X H J u s) =
      fun s => ∑ p ∈ Q, ∑ m ∈ mids X J, f p m s := by
    funext s
    simp only [signal,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro m _
    by_cases ht : sensed X H u s (p*m) <;> simp [ht,f,atom,Set.indicator]; ring
  rw [fourierCoeff,he,integral_finset_sum _ (fun p _ => integrable_finset_sum _ (fun m _ => hf p m))]
  apply sum_congr rfl
  intro p _
  rw [integral_finset_sum _ (fun m _ => hf p m)]
  apply sum_congr rfl
  intro m _
  unfold f
  rw [integral_const_mul,atom_eval,Nat.cast_mul]

end
end Liouville.Mellin
