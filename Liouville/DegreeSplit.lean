import Liouville.GeometryBridge
import Liouville.Kernel

namespace Liouville.Subgrid
open Finset
noncomputable section
variable {k d N r : ℕ}

def extendZero (c : Index k d → ℝ) (i : Multi k d) :=
  if h : 1 ≤ deg i then c ⟨i,h⟩ else 0

theorem extend_sum (c : Index k d → ℝ) (z : Fin k → ℝ) :
    ∑ i, extendZero c i * monomial i z = poly c z := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Multi k d => 1 ≤ deg i)]
  have hn : (∑ i : {i : Multi k d // ¬ 1 ≤ deg i}, extendZero c i.val * monomial i.val z) = 0 :=
    sum_eq_zero fun i _ => by rw [extendZero,dif_neg i.property,zero_mul]
  rw [hn,add_zero]
  apply sum_congr rfl
  intro i _
  rw [extendZero,dif_pos i.property]

theorem poly_injective {c e : Index k d → ℝ}
    (h : ∀ z : Fin k → ℤ, poly c (fun i => z i) = poly e (fun i => z i)) :
    c = e := by
  have he : extendZero c = extendZero e := by
    apply unique_coefficients
    intro z
    rw [extend_sum,extend_sum]
    simpa only [Int.cast_natCast] using h (fun i => (z i:ℤ))
  funext i
  simpa only [extendZero,dif_pos i.property] using congrFun he i.val

def supports {R : Type} [Zero R] (r : ℕ) (c : Index k d → R) :=
  ∀ i, r < order i → c i = 0

def cutDegree {R : Type} [Zero R] (r : ℕ) (c : Index k d → R) (i : Index k d) :=
  if r < order i then 0 else c i

theorem cut_support {R : Type} [Zero R] (c : Index k d → R) (r : ℕ) :
    supports r (cutDegree r c) := fun _ h => if_pos h

theorem combine_split (hn : 0 < N) (a : Index k d → ℤ) (v : Index k d → ℝ)
    (z : Fin k → ℤ) :
    poly (fun i => (a i:ℝ) + v i / (N:ℝ)^order i) (fun j => z j) =
      (intPoly a z:ℝ) + poly v (fun j => (z j:ℝ)/N) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have he := rescale (fun i => v i / (N:ℝ)^order i) hp (fun j => (z j:ℝ))
  simp only [div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')] at he
  rw [← he]
  unfold poly intPoly monomial
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow,add_mul,sum_add_distrib]

theorem supported_split (hn : 0 < N) {c : Index k d → ℝ} (hc : supports r c)
    {a : Index k d → ℤ} {v : Index k d → ℝ}
    (h : ∀ z : Fin k → ℤ, poly c (fun i => z i) =
      (intPoly a z:ℝ) + poly v (fun j => (z j:ℝ)/N)) (z : Fin k → ℤ) :
    poly c (fun i => z i) = (intPoly (cutDegree r a) z:ℝ) +
      poly (cutDegree r v) (fun j => (z j:ℝ)/N) := by
  have he := poly_injective (fun z => (h z).trans (combine_split hn a v z).symm)
  rw [← combine_split hn]
  apply congrArg (fun w => poly w (fun i => (z i:ℝ)))
  funext i
  by_cases hi : r < order i
  · simp [cutDegree,hi,hc i hi]
  simp only [cutDegree,if_neg hi]
  exact congrFun he i

theorem cut_bound {v : Index k d → ℝ} {A : ℝ} (ha : 0 ≤ A) (hv : ∀ i, |v i| ≤ A)
    (r : ℕ) : ∀ i, |cutDegree r v i| ≤ A := by
  intro i
  unfold cutDegree
  split
  · simpa using ha
  exact hv i

end
end Liouville.Subgrid
