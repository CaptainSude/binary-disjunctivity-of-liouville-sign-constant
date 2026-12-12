import Liouville.RigidBad
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

variable {G : Type} [Group G] {Γ : Subgroup G} {m r : ℕ} {A B : ℕ} {L : ℝ}
  {g U : ℝ → G}

structure Layer {G : Type} [Group G] (Γ : Subgroup G) (m r : ℕ) where
  hor : G → Fin m → ℝ
  ver : G → Fin r → ℝ
  separate : ∀ y z, hor y = hor z → ver y = ver z → y = z
  integral_h : ∀ y ∈ Γ, ∀ i, Integer (hor y i)
  integral_v : ∀ y ∈ Γ, ∀ j, Integer (ver y j)
  forms : (Fin m → ℤ) → Fin r → Fin m → ℤ
  conjugate_h : ∀ z y, hor (y⁻¹*z*y) = hor z
  conjugate_v : ∀ z y u, (∀ i, hor z i = (u i:ℤ)) → ∀ j,
    ver (y⁻¹*z*y) j = ver z j + ∑ i, (forms u j i:ℝ) * hor y i

namespace Layer
variable (R : Layer Γ m r)

def Family (B : ℕ) := Fintype.piFinset (fun _ : Fin m => Icc (-(B:ℤ)) (B:ℤ))

def tests (B : ℕ) : Finset (Fin m → ℤ) :=
  (((Family (m:=m) B) ×ˢ (univ : Finset (Fin r))).image
    (fun e => R.forms e.1 e.2)).erase 0

theorem size (B : ℕ) : (R.tests B).card ≤ (2*B+1)^m*r := by
  apply card_erase_le.trans
  apply card_image_le.trans
  have hs : (Icc (-(B:ℤ)) (B:ℤ)).card = 2*B+1 := by rw [Int.card_Icc]; omega
  simp [card_product,Family,Fintype.card_piFinset,hs]

theorem center {z : G} {u : Fin m → ℤ} (hh : ∀ i, R.hor z i = (u i:ℝ))
    (h : ∀ j, R.forms u j = 0) : z ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  have he : y⁻¹*z*y = z := by
    apply R.separate _ _ (R.conjugate_h _ _)
    funext j
    rw [R.conjugate_v z y u hh j]
    simp [h]
  calc
    _ = y*(y⁻¹*z*y) := by rw [he]
    _ = _ := by group

def FormValue (g : ℝ → G) (k : Fin m → ℤ) (t : ℝ) :=
  ∑ i, (k i:ℝ) * R.hor (g t) i

def Horizontal (d : ℕ) (g : ℝ → G) :=
  ∀ i, ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, R.hor (g t) i = p.eval t

theorem value {k : Fin m → ℤ} (h : R.Horizontal d g) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, R.FormValue g k t = p.eval t := by
  choose f hd he using h
  refine ⟨∑ i, C (k i:ℝ)*f i, natDegree_sum_le_of_forall_le _ _
    (fun i _ => (natDegree_C_mul_le _ _).trans (hd i)),fun t => ?_⟩
  simp [FormValue,eval_finset_sum,he]

end Layer
end
end Liouville.Tower.Priming
