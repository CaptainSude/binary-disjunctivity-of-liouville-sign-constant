import Liouville.DriftApprox
namespace Liouville.Collision
open Finset
noncomputable section

variable {b : ℕ} {U ε L M K q Q : ℝ}

def liftZ (m : Fin b → ℤ) : Fin b → ℝ := fun j => (m j : ℝ)

theorem lift_pair (m l : Fin b → ℤ) :
    liftZ m ⬝ᵥ liftZ l = ((m ⬝ᵥ l : ℤ) : ℝ) := by
  simp [dotProduct,liftZ]

theorem pair_bound {u v : Fin b → ℝ} (hu : ∀ j, |u j| ≤ M) (hv : ∀ j, |v j| ≤ K) :
    |u ⬝ᵥ v| ≤ b*(M*K) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hh : ∀ j ∈ (univ : Finset (Fin b)), |u j*v j| ≤ M*K := by
    intro j _
    rw [abs_mul]
    exact mul_le_mul (hu j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hu j))
  simpa using sum_le_sum hh

theorem phase_near {a v : Fin b → ℝ} {m l : Fin b → ℤ} {B : ℝ}
    (hm : ∀ j, |(m j:ℝ)-q*v j| ≤ M)
    (ha : ∀ j, |(a+liftZ l) j| ≤ K)
    (hB : |v ⬝ᵥ (a+liftZ l)-B| ≤ ε) :
    |((-(m ⬝ᵥ l):ℤ):ℝ) - (liftZ m ⬝ᵥ a - q*B)| ≤ b*(M*K)+|q| * ε := by
  have ht := pair_bound (u := liftZ m - q • v) hm ha
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at ht
  have he := mul_le_mul_of_nonneg_left hB (abs_nonneg q)
  rw [← abs_mul] at he
  apply le_trans _ (add_le_add ht he)
  rw [Int.cast_neg,← lift_pair]
  apply le_trans _ (abs_add_le _ _)
  rw [dotProduct_add,dotProduct_add,← abs_neg (_ + _)]
  exact le_of_eq (by congr 1; ring)

def LinearTrack (a : ℝ → Fin b → ℝ) (w : Fin b → ℝ) (L : ℝ) :=
  ∀ t s : ℝ, |t| ≤ 2 → |s| ≤ 2 → ∀ j, |(a t - a s - (t-s) • w) j| ≤ L*|t-s|

theorem phase_speed {a : ℝ → Fin b → ℝ} {w : Fin b → ℝ} {m : Fin b → ℤ} {B : ℝ → ℝ}
    (ha : LinearTrack a w L) (hm : ∀ j, |(m j:ℝ)| ≤ M) (hq : |q| ≤ Q)
    (hB : ∀ t s : ℝ, |t| ≤ 2 → |s| ≤ 2 → |B t-B s| ≤ K*|t-s|)
    {t s : ℝ} (ht : |t| ≤ 2) (hs : |s| ≤ 2) :
    |(liftZ m ⬝ᵥ a t - q*B t)-(liftZ m ⬝ᵥ a s - q*B s) -
      (liftZ m ⬝ᵥ w)*(t-s)| ≤ (b*(M*L)+Q*K)*|t-s| := by
  have hu := pair_bound (u := liftZ m) hm (ha t s ht hs)
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hu
  have hv := mul_le_mul hq (hB t s ht hs) (abs_nonneg _) ((abs_nonneg _).trans hq)
  rw [← abs_mul] at hv
  apply le_trans _ (le_trans (add_le_add hu hv) (le_of_eq (by ring)))
  apply le_trans _ (abs_sub _ _)
  exact le_of_eq (by congr 1; ring)

theorem phase_drift {C : Cells} {S : Finset ℕ} {z : ℕ → ℤ} {f : ℝ → ℝ}
    (hs : S ⊆ C.ids) (hl : ∀ i ∈ S, |C.left i| ≤ 1)
    (hb : ∀ i ∈ S, ∀ t ∈ Set.Icc (C.left i) (C.right i), |t| ≤ 2)
    (hf : ∀ t s : ℝ, |t| ≤ 2 → |s| ≤ 2 → |f t-f s-U*(t-s)| ≤ L*|t-s|)
    (hz : ∀ i ∈ S, ∀ t ∈ Set.Icc (C.left i) (C.right i), |(z i:ℝ)-f t| ≤ ε) :
    Drift C S z U L ε := by
  refine ⟨hs,hl,?_⟩
  intro i hi j hj t ht
  have hi' := abs_le.mp (hz i hi t ht)
  have hj' := abs_le.mp (hz j hj _ ⟨le_rfl,(C.positive j (hs hj)).le⟩)
  have hf' := abs_le.mp (hf t (C.left j) (hb i hi t ht) (by linarith [hl j hj]))
  rw [abs_le]
  constructor <;> linarith

end
end Liouville.Collision
