import Liouville.SpectrumPhase
namespace Liouville.Spectrum
open MeasureTheory Collision AddCircle
open scoped ComplexConjugate
noncomputable section
variable {T : ℝ} [hT : Fact (0 < T)]
open Finset
variable {A : Mesh} (G : Graph A)

def amplitude (k : ℤ) := ‖∑ p ∈ G.band, phase p k‖ / (G.band.card:ℝ)

theorem amplitude_unit (k : ℤ) : amplitude G k ≤ 1 := by
  have hp : 0 < (G.band.card:ℝ) := by exact_mod_cast card_pos.mpr G.populated
  rw [amplitude,div_le_iff₀ hp,one_mul]
  apply (norm_sum_le _ _).trans
  simp [phase_norm]

omit hT in
theorem multiplier (ht : T = 32*A.Y) (k : ℤ) :
    (∑ i ∈ G.band ×ˢ G.band, fourier k (Collision.shift A.Y i : AddCircle T)) /
      (G.band.card:ℂ)^2 = ((amplitude G k ^ 2 : ℝ) : ℂ) := by
  have hp (p) (h : p ∈ G.band) := G.positive.trans_le (G.dyadic p h).1
  rw [sum_product,amplitude,div_pow,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_natCast,
    ← Complex.conj_mul',mul_comm (conj _),map_sum,sum_mul]
  congr 1
  apply sum_congr rfl
  intro p h
  rw [mul_sum]
  exact sum_congr rfl fun q hq => shift_phase A.positive ht (hp p h) (hp q hq) k

def avg (U V : Set (AddCircle T)) :=
  (∑ i ∈ G.band ×ˢ G.band,
    haarAddCircle.real (U ∩ slide V (Collision.shift A.Y i : AddCircle T))) / (G.band.card:ℝ)^2

theorem spectrum (ht : T = 32*A.Y) {U V : Set (AddCircle T)}
    (hu : MeasurableSet U) (hv : MeasurableSet V) :
    HasSum (fun k => ((amplitude G k ^ 2 : ℝ) : ℂ) * (conj (coeff U k) * coeff V k))
      (avg G U V : ℂ) := by
  let h := fun i => (Collision.shift A.Y i : AddCircle T)
  have hs (i : ℕ × ℕ) (_ : i ∈ G.band ×ˢ G.band) := correlation hu
    (show MeasurableSet (slide V (h i)) from hv.preimage (measurable_id.add_const _))
  have he := (hasSum_sum hs).div_const ((G.band.card:ℂ)^2)
  simp only [translated hv,← Complex.ofReal_sum] at he
  rw [avg,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  convert he using 1
  funext k
  rw [← multiplier G ht,div_mul_eq_mul_div,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold h
  ring
end
end Liouville.Spectrum
