import Liouville.NewtonDegree
namespace Liouville.Subgrid
open Finset Interval
noncomputable section
variable {k d r : ℕ}

theorem differences_add {F G : BoxTest k} (hf : differences r F) (hg : differences r G) :
    differences r (fun n => F n + G n) := by
  induction r generalizing F G with
  | zero =>
    rw [differences] at *
    exact fun x => by rw [hf,hg,add_zero]
  | succ r ih =>
    rw [differences] at *
    intro h
    have he : (fun x => F (x+h) + G (x+h) - (F x + G x)) =
        fun x => (F (x+h)-F x) + (G (x+h)-G x) := by funext x; ring
    rw [he]
    exact ih (hf h) (hg h)

theorem differences_sum {I : Type} (s : Finset I) (V : I → BoxTest k)
    (h : ∀ i ∈ s, differences r (V i)) :
    differences r (fun n => ∑ i ∈ s, V i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact differences_zero _ (fun _ => by simp)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact differences_add (h i (mem_insert_self _ _)) (ih (fun j hj =>
      h j (mem_insert_of_mem hj)))

theorem strict_multi {b : Fin k → ℤ} {a m : Multi k d} (hne : entry b a m ≠ 0)
    (ne : a ≠ m) : deg a < deg m := by
  have h := below hne
  apply sum_lt_sum (s := univ) (fun i _ => h i)
  by_contra! hn
  exact ne (funext fun i => Fin.ext (le_antisymm (h i) (hn i (mem_univ _))))

theorem monomial_degree (a : Multi k d) (c : ℝ) (h : deg a < r) :
    differences r (fun n => c * monomial a (fun i => n i)) := by
  induction r generalizing a c with
  | zero => omega
  | succ r ih =>
    rw [differences]
    intro u
    let b := fun i => (u i:ℤ)
    let V := fun m : Multi k d => fun n : Fin k → ℕ =>
      c * (entry b m a:ℝ) * monomial m (fun i => (n i:ℝ))
    have he (n : Fin k → ℕ) :
        c*monomial a (fun i => ((n+u) i:ℝ)) - c*monomial a (fun i => (n i:ℝ)) =
          ∑ m ∈ univ.erase a, V m n := by
      have ht := expand_monomial 1 b (fun i => (n i:ℝ)) a
      simp only [one_mul,one_pow,b,Int.cast_natCast] at ht
      have hz : c*monomial a (fun i => ((n+u) i:ℝ)) = ∑ m, V m n := by
        simp only [Pi.add_apply,Nat.cast_add,ht,mul_sum,V,b]
        apply sum_congr rfl
        intro m _
        ring
      rw [hz,← add_sum_erase _ _ (mem_univ a)]
      have hx : V a n = c*monomial a (fun i => (n i:ℝ)) := by simp [V,diagonal]
      rw [hx,add_sub_cancel_left]
    simp_rw [he]
    apply differences_sum
    intro m hm
    by_cases hs : entry b m a = 0
    · exact differences_zero _ (fun _ => by simp [V,hs])
    exact ih m _ (by have := strict_multi hs (mem_erase.mp hm).1; omega)

theorem support_degree {c : Index k d → ℝ} (h : supports r c) :
    differences (r+1) (fun n => poly c (fun i => n i)) := by
  unfold poly
  apply differences_sum univ (fun m : Index k d => fun n : Fin k → ℕ =>
    c m * monomial m.val (fun i => (n i:ℝ)))
  intro m _
  by_cases hm : r < order m
  · exact differences_zero _ (fun _ => by simp [h m hm])
  exact monomial_degree _ _ (Nat.lt_succ_of_le (le_of_not_gt hm))

end
end Liouville.Subgrid
