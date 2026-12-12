import Liouville.CyclicMean

namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {G : Type} [Fintype G] [CommRing G] {I : Type}

def cube : ℕ → (G → ℝ) → ℝ
  | 0, f => avg f
  | d+1, f => avg (fun h => cube d (fun q => f q * f (q+h)))

def forms (s : Finset I) (v : I → G) (b : I → G → ℝ) (f : G → ℝ) :=
  avg (fun x => avg (fun q => f q * ∏ i ∈ s, b i (x + v i * q)))

theorem shear (t : G) (F : G → G → ℝ) :
    avg (fun x => avg (fun q => F (x-t*q) q)) = avg (fun x => avg (F x)) := by
  rw [swap (fun x q => F (x-t*q) q),swap F]
  congr 1
  funext q
  simpa only [sub_eq_add_neg] using translate (-(t*q)) (fun x => F x q)

def shifted (v : I → G) (b : I → G → ℝ) (a : I) (h : G) (i : I) (z : G) :=
  b i z * b i (z+(v i-v a)*h)

theorem remove [DecidableEq I] (s : Finset I) (a : I) (ha : a ∉ s) (v : I → G)
    (b : I → G → ℝ) (hb : ∀ i z, |b i z| ≤ 1) (f : G → ℝ) :
    forms (insert a s) v b f ^ 2 ≤
      avg (fun h => forms s v (shifted v b a h) (fun q => f q * f (q+h))) := by
  let F := fun x q => f q * ∏ i ∈ s, b i (x-v a*q + v i*q)
  have eq : forms (insert a s) v b f = avg (fun x => b a x * avg (F x)) := by
    unfold forms
    rw [← shear (v a)]
    congr 1
    funext x
    rw [mul_avg]
    congr 1
    funext q
    simp only [prod_insert ha,sub_add_cancel,F]
    ring
  rw [eq]
  apply le_trans ((uniform G).cs (b a) (fun x => avg (F x)) (hb a))
  change avg (fun x => avg (F x) * avg (F x)) ≤ _
  simp_rw [expand]
  rw [swap]
  apply mono
  intro h
  unfold forms
  rw [← shear (v a) (fun x q => f q * f (q+h) * ∏ i ∈ s, shifted v b a h i (x+v i*q))]
  apply le_of_eq
  congr 1
  funext x
  congr 1
  funext q
  dsimp only [F,shifted]
  rw [prod_mul_distrib,mul_mul_mul_comm (f q)]
  congr 2
  apply prod_congr rfl
  intro i _
  congr 1
  ring

theorem von_neumann (s : Finset I) (v : I → G) (b : I → G → ℝ)
    (hb : ∀ i z, |b i z| ≤ 1) (f : G → ℝ) :
    forms s v b f ^ (2^s.card) ≤ cube s.card f := by
  classical
  induction s using Finset.induction_on generalizing b f with
  | empty => simp [forms,cube,avg_const]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha,pow_succ',pow_mul,cube]
    apply le_trans (pow_le_pow_left₀ (sq_nonneg _) (remove s a ha v b hb f) _)
    apply le_trans (power_avg _ _)
    apply mono
    intro h
    exact ih _ (fun i z => small_mul (hb i z) (hb i _)) _

end
end Liouville.Residues.Cyclic
