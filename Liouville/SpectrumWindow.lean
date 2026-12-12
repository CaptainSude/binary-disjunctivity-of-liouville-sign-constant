import Liouville.SpectrumMultiplier
namespace Liouville.Spectrum
open MeasureTheory Collision AddCircle
open scoped ComplexConjugate
noncomputable section
variable {T : ℝ} [hT : Fact (0 < T)]
open Finset
variable {A : Mesh} (G : Graph A)

def cutoff (Y : ℝ) (D : ℕ) := ⌈512*(Y^D)^4*Y⌉₊

def PrimeBound (D : ℕ) (C ε : ℝ) :=
  ∀ k : ℤ, k.natAbs ≤ cutoff A.Y D → amplitude G k ≤ C / den k + ε

variable {G} {D : ℕ} {C ε : ℝ}
theorem envelope (hb : PrimeBound G D C ε) :
    Envelope (cutoff A.Y D) (2*C^2) (2*ε^2) (fun k => amplitude G k ^ 2) := by
  have ha (k : ℤ) : 0 ≤ amplitude G k := by unfold amplitude; positivity
  refine ⟨by positivity,by positivity,?_,fun k => by nlinarith [ha k,amplitude_unit G k]⟩
  intro k hk
  apply (pow_le_pow_left₀ (ha k) (hb k hk) 2).trans
  have he : 2*C^2*decay k = 2*(C/den k)^2 := by unfold decay; rw [div_pow]; ring
  rw [he]
  nlinarith [sq_nonneg (C/den k - ε)]

theorem avg_bound (hb : PrimeBound G D C ε) (ht : T = 32*A.Y)
    {U V : Set ℝ} (hu : SimpleSet A.Y D U) (hv : SimpleSet A.Y D V) :
    avg G (project T U) (project T V) ≤
      4*(2*C^2)*(volume.real U/T*(volume.real V/T)) +
      2*ε^2*Real.sqrt (volume.real U/T*(volume.real V/T)) +
      16*(A.Y^D)^2/((cutoff A.Y D:ℝ)+1) := by
  have hs := spectrum G ht (compact_project T (compact_simple hu)).measurableSet
    (compact_project T (compact_simple hv)).measurableSet
  apply le_trans _ (bound (profile A.positive ht hu) (profile A.positive ht hv) (envelope hb) hs ?_)
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  intro k
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (amplitude G k)),
    RCLike.norm_conj]
  exact le_rfl

theorem compare_avg (G : Graph A) (ht : T = 32*A.Y)
    {U V : Set ℝ} (hu : SimpleSet A.Y D U) (hv : SimpleSet A.Y D V) :
    (∑ i ∈ G.band ×ˢ G.band, volume.real {t : ℝ | t ∈ U ∧ t+Collision.shift A.Y i ∈ V}) /
      ((G.band.card:ℝ)^2*A.Y) ≤ 32*avg G (project T U) (project T V) := by
  have hy := A.positive
  have he := sum_le_sum (s := G.band ×ˢ G.band) fun i _ =>
    overlap hy ht hu hv (Collision.shift A.Y i)
  rw [← sum_div,div_le_iff₀ hT.out] at he
  conv_rhs at he => rhs; rw [ht]
  unfold avg
  have hp : 0 < (G.band.card:ℝ) := by exact_mod_cast card_pos.mpr G.populated
  field_simp
  linarith
end
end Liouville.Spectrum
