import Liouville.NewtonRow
namespace Liouville.Subgrid
open Finset Interval
noncomputable section
variable {k d r : ℕ}

def putZero (x : Fin k → ℕ) : Fin (k+1) → ℕ := Fin.cons 0 x
def axis (k : ℕ) : Fin (k+1) → ℕ := Fin.cons 1 (fun _ => 0)

theorem putZero_add (x h : Fin k → ℕ) : putZero (x+h) = putZero x + putZero h := by
  funext i
  cases i using Fin.cases <;> simp [putZero]

theorem restrict_degree {F : BoxTest (k+1)} (hf : differences r F) :
    differences r (fun x => F (putZero x)) := by
  induction r generalizing F with
  | zero =>
    rw [differences] at *
    exact fun x => hf _
  | succ r ih =>
    rw [differences] at *
    intro h
    simp only [putZero_add]
    exact ih (hf (putZero h))

theorem choose_cons (y : Fin (d+1) → Multi k d → ℝ) (n : Fin (k+1) → ℕ) :
    choosePoly (k := k+1) (d := d) (fun a => y (a 0) (Fin.tail a)) n =
      ∑ i, choosePoly (y i) (Fin.tail n) * ((n 0).choose i.val:ℝ) := by
  unfold choosePoly
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin (d+1))),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  change y (Fin.cons (α := fun _ : Fin (k+1) => Fin (d+1)) i a 0) (Fin.tail (Fin.cons (α := fun _ : Fin (k+1) => Fin (d+1)) i a)) * chooseMonomial (Fin.cons (α := fun _ : Fin (k+1) => Fin (d+1)) i a) n = _
  rw [Fin.cons_zero,Fin.tail_cons,chooseMonomial,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,chooseMonomial,Fin.tail]
  ring

theorem newton_box {F : BoxTest k} (hr : r ≤ d+1) (hf : differences r F) :
    ∃ y : Multi k d → ℝ, (∀ a, r ≤ deg a → y a = 0) ∧ ∀ n, F n = choosePoly y n := by
  induction k generalizing r with
  | zero =>
    refine ⟨fun _ => F 0,?_,fun n => ?_⟩
    · intro a ha
      simp [deg] at ha
      subst r
      exact hf _
    unfold choosePoly
    rw [Fintype.sum_eq_single 0 (fun a ha => (ha (Subsingleton.elim _ _)).elim)]
    simp [chooseMonomial,Subsingleton.elim n 0]
  | succ k ih =>
    let G := fun i : Fin (d+1) => fun x : Fin k → ℕ => delta (axis k) i.val F (putZero x)
    have hg (i : Fin (d+1)) : differences (r-i.val) (G i) :=
      restrict_degree (delta_degree _ _ hf)
    choose y hy he using fun i => ih ((Nat.sub_le r i.val).trans hr) (hg i)
    refine ⟨fun a => y (a 0) (Fin.tail a),?_,fun n => ?_⟩
    · intro a ha
      rw [deg,Fin.sum_univ_succ] at ha
      exact hy (a 0) _ (Nat.sub_le_iff_le_add'.mpr ha)
    have hx : (fun i => putZero (Fin.tail n) i + n 0 * axis k i) = n := by
      funext i
      cases i using Fin.cases <;> simp [putZero,axis,Fin.tail]
    have h := newton_row (axis k) (putZero (Fin.tail n)) (n 0) hr hf
    rw [hx] at h
    rw [choose_cons,h]
    apply sum_congr rfl
    exact fun i _ => congrArg (fun z : ℝ => z * ((n 0).choose i.val:ℝ)) (he i (Fin.tail n))

end
end Liouville.Subgrid
