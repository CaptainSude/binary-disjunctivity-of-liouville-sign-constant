import Liouville.TileInverseClock
namespace Liouville.Tile
open Finset Filter Tower Collision Polynomial
open scoped Classical
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {C : Coeff.Chart M}
  {b d n h : ℕ} {x y L Y t : ℝ}

/-- Restore the original input variable before applying the integer form m. -/
def restored (n : ℕ) (m : Fin h → ℤ) (a : Fin h → ℝ[X]) :=
  ∑ j, Polynomial.C (m j:ℝ) * (a j).comp (Polynomial.C (n:ℝ)*X)

theorem restored_eval (n : ℕ) (m : Fin h → ℤ) (a : Fin h → ℝ[X]) (t : ℝ) :
    (restored n m a).eval t = ∑ j, (m j:ℝ)*(a j).eval (n*t) := by
  simp only [restored,eval_finset_sum,eval_mul,eval_C,eval_comp,eval_X]

theorem restored_degree (n : ℕ) (m : Fin h → ℤ) {a : Fin h → ℝ[X]}
    (ha : ∀ j, (a j).natDegree ≤ d) : (restored n m a).natDegree ≤ d := by
  have hs : (Polynomial.C (n:ℝ)*X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by simp)
  refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  exact (natDegree_C_mul_le _ _).trans
    (natDegree_comp_le.trans ((Nat.mul_le_mul (ha j) hs).trans_eq (Nat.mul_one _)))

theorem restored_integral {p : ℝ[X]} {m : Fin h → ℤ} {a : Fin h → ℝ[X]}
    {v : ℝ → Fin h → ℝ}
    (hp : ∀ t, (∑ j, (m j:ℝ)*v t j) = p.eval t)
    (hi : ∀ z : ℤ, ∀ j, Coeff.Near b 0 (v z j - (a j).eval ((n:ℝ)*z))) :
    IntegralPoly (Polynomial.C (b:ℝ)*(p-restored n m a)) := by
  intro z
  choose k hk using fun j => Coeff.near_zero_iff.mp (hi z j)
  refine ⟨∑ j, m j*k j,?_⟩
  rw [eval_mul,eval_C,eval_sub,restored_eval,← hp,← sum_sub_distrib,mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul,← hk]
  ring

theorem restored_pullback {p : ℝ[X]} {m : Fin h → ℤ} {a : Fin h → ℝ[X]}
    {v : ℝ → Fin h → ℝ}
    (hL : 0 < L) (hY : 2 ≤ Y) (hx : Y ≤ x) (hd : p.natDegree ≤ d)
    (ha : ∀ j, (a j).natDegree ≤ d)
    (hp : ∀ t, (∑ j, (m j:ℝ)*v t j) = p.eval t)
    (hi : ∀ z : ℤ, ∀ j, Coeff.Near b 0 (v z j - (a j).eval ((n:ℝ)*z))) :
    Pullback p (Priming.window x L)
      (fun s => liftZ m ⬝ᵥ (fun j => (a j).eval (clock (n*L) x Y s))) d b 2 0 := by
  refine ⟨p-restored n m a,0,hd,
    (natDegree_sub_le _ _).trans (max_le hd (restored_degree _ _ ha)),
    restored_integral hp hi,?_⟩
  intro t ht
  obtain ⟨s,hs,he⟩ := clock_window hL hY hx ht n
  refine ⟨s,hs,?_⟩
  simp only [sub_sub_cancel,restored_eval,he,sub_zero,dotProduct,liftZ,sub_self,
    abs_zero,le_refl]

end
end Liouville.Tile
