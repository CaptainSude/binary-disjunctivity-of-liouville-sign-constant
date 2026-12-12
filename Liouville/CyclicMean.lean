import Liouville.VanDerCorput

namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {G : Type} [Fintype G] [Nonempty G]

def uniform (G : Type) [Fintype G] [Nonempty G] : ProbMean G where
  E := {
    toFun := fun f => (∑ x, f x) / Fintype.card G
    map_add' := by simp [sum_add_distrib,add_div]
    map_smul' := by simp [← mul_sum,mul_div_assoc] }
  mono := fun h => div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
  one := by simp [Fintype.card_ne_zero]

def avg (f : G → ℝ) := (uniform G).E f

theorem avg_const (r : ℝ) : avg (fun _ : G => r) = r := (uniform G).constant r

theorem mono {f g : G → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  (uniform G).mono h

theorem mul_avg (a : ℝ) (f : G → ℝ) : a * avg f = avg (fun x => a * f x) :=
  ((uniform G).E.map_smul a f).symm

theorem avg_mul (a : ℝ) (f : G → ℝ) : avg f * a = avg (fun x => f x * a) := by
  simp only [mul_comm _ a,mul_avg]

theorem swap (f : G → G → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,uniform,LinearMap.coe_mk,AddHom.coe_mk,← sum_div]
  rw [sum_comm]

theorem sq_avg (f : G → ℝ) : (avg f)^2 ≤ avg (fun i => (f i)^2) := by
  simpa only [one_mul,sq] using (uniform G).cs (fun _ => 1) f (fun _ => by simp)

theorem power_avg (f : G → ℝ) (d : ℕ) :
    avg f ^ (2^d) ≤ avg (fun i => f i ^ (2^d)) := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (sq_avg f) _).trans ?_
    simpa only [pow_succ' 2 d,pow_mul] using ih (f := fun x => f x ^ 2)

variable [AddCommGroup G]

theorem translate (v : G) (f : G → ℝ) : avg (fun x => f (x+v)) = avg f := by
  change (∑ x, f (x+v)) / _ = (∑ x, f x) / _
  rw [Fintype.sum_equiv (Equiv.addRight v) (fun x => f (x+v)) f (fun _ => rfl)]

theorem expand (f : G → ℝ) :
    avg f * avg f = avg (fun h => avg (fun q => f q * f (q+h))) := by
  rw [swap (fun h q => f q * f (q+h)),avg_mul]
  congr 1
  funext q
  rw [← mul_avg]
  simp_rw [add_comm q]
  rw [translate]

end
end Liouville.Residues.Cyclic
