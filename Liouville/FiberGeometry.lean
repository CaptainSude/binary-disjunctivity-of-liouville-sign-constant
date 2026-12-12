import Liouville.SamplingInduction
namespace Liouville.Subgrid
open Interval
noncomputable section
variable {k d m N J : ℕ}

def smoothValue (N : ℕ) (v : Index k d → ℝ) (x : Fin k → ℕ) :=
  poly v (fun i => (x i:ℝ)/N)

def fiberValue (a : Index k d → ℤ) (x : Fin k → ℕ) :=
  intPoly a (fun i => x i)

def FiberModel (V : Set (BoxTest k)) (m N : ℕ) (C : ℝ) (F : BoxTest k)
    (a : Index k d → ℤ) (v : Index k d → ℝ) :=
  ∀ y : Fin k → ℕ, (∀ i, y i < N) →
    ∃ G ∈ V, ∀ x : Fin k → ℕ, (∀ i, x i < N) →
      fiberValue a x ≡ fiberValue a y [ZMOD m] →
      |F x - G x| ≤ C * |smoothValue N v x - smoothValue N v y|

def Progressions (V : Set (BoxTest k)) :=
  ∀ G ∈ V, ∀ y : Fin k → ℕ, ∀ m : ℕ, 0 < m →
    (fun n => G (fun i => y i + m*n i)) ∈ V

theorem smooth_close {v : Index k d → ℝ} {D : ℝ} (hv : ∀ i, |v i| ≤ D)
    (hn : 0 < N) (hj : 0 < J) {x y : Fin k → ℕ}
    (hx : ∀ i, x i < N) (hy : ∀ i, y i ≤ x i) (hs : ∀ i, J * (x i - y i) ≤ N) :
    |smoothValue N v x - smoothValue N v y| ≤
      Fintype.card (Index k d) * (D*((1/(J:ℝ))*(k*d:ℕ))) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have ht : 0 < (J:ℝ) := by exact_mod_cast hj
  apply poly_change hv (by positivity : (0:ℝ) ≤ 1/J)
  · intro i
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (x i:ℝ)/N),div_le_iff₀ hp,one_mul]
    exact Nat.cast_le.mpr (hx i).le
  · intro i
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (y i:ℝ)/N),div_le_iff₀ hp,one_mul]
    exact Nat.cast_le.mpr ((hy i).trans (hx i).le)
  intro i
  rw [← sub_div,← Nat.cast_sub (hy i),abs_of_nonneg (by positivity :
    (0:ℝ) ≤ ((x i-y i:ℕ):ℝ)/N),div_le_div_iff₀ hp ht,one_mul,mul_comm]
  exact_mod_cast hs i

theorem fiber_freeze {V : Set (BoxTest k)} {C D ε : ℝ} {F : BoxTest k}
    {a : Index k d → ℤ} {v : Index k d → ℝ}
    (hV : Progressions V) (hm : 0 < m) (hn : 0 < N) (hj : 0 < J)
    (hc : 0 ≤ C) (hv : ∀ i, |v i| ≤ D) (h : FiberModel V m N C F a v)
    (he : C*(Fintype.card (Index k d) * (D*((1/(J:ℝ))*(k*d:ℕ)))) ≤ ε) :
    Freezes V m J N ε F := by
  intro H hh hl y hy
  obtain ⟨G,hg,hg'⟩ := h y (fun i => by have := hy i; omega)
  refine ⟨_,hV G hg y m hm,fun n => ?_⟩
  let x := fun i => y i + m*(n i).val
  have hx (i) : x i < N := lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_left m (by omega : (n i).val ≤ H-1)) _) (hy i)
  have heq : fiberValue a x ≡ fiberValue a y [ZMOD m] := by
    apply periodic
    intro i
    unfold x Int.ModEq
    rw [Nat.cast_add,Nat.cast_mul,Int.add_mul_emod_self_left]
  have hs (i) : J * (x i - y i) ≤ N := by
    rw [show x i - y i = m*(n i).val by unfold x; omega]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (n i).isLt.le)).trans hl
  exact (hg' x hx heq).trans ((mul_le_mul_of_nonneg_left
    (smooth_close hv hn hj hx (fun i => Nat.le_add_right _ _) hs) hc).trans he)

def Geometry (k : ℕ) : ℕ → Set (BoxTest k) → Prop
  | 0, U => ∀ F ∈ U, ∃ c : ℝ, |c| ≤ 1 ∧ ∀ x, F x = c
  | n+1, U => (∀ F ∈ U, ∀ x, |F x| ≤ 1) ∧
      ∀ η : ℝ, 0 < η →
        ∃ (B D m : ℕ) (L C : ℝ) (V : Set (BoxTest k)),
        0 < m ∧ 1 ≤ L ∧ 0 ≤ C ∧ Progressions V ∧ Geometry k n V ∧
        ∀ N : ℕ, 0 < N → ∀ F ∈ U,
        ∃ (haar : ℝ) (coeff : Fin B → Index k D → ℝ),
          CharacterInput N F η L haar coeff ∧
          ∀ i (a : Index k D → ℤ) (v : Index k D → ℝ),
            (∀ j, |v j| ≤ allowance k D L*(scale k D)^(k*D)) →
            (∀ z : Fin k → ℤ, poly (coeff i) (fun j => (z j:ℝ)) =
              (intPoly a z:ℝ) + poly v (fun j => (z j:ℝ)/N)) →
            FiberModel V m N C F a v

end
end Liouville.Subgrid
