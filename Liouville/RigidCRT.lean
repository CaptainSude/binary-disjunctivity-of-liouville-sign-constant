import Liouville.RigidLocal
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

def val (p : ℝ[X]) (t : ℝ) (i : ℕ) := p.eval (i*t)

theorem val_diff (i k : ℕ) :
    val (diff p (k*t)) t i = val p t (i+k) - val p t i := by
  simp [val,diff_eval,add_mul]

theorem unit_diff (i : ℕ) :
    val (diff p t) t i = val p t (i+1) - val p t i := by
  simpa using val_diff (p:=p) (t:=t) i 1

theorem chain (f : ℕ → ℝ) (h : ∀ i, Local a (f (i+1)-f i)) (k : ℕ) :
    Local a (f k - f 0) := by
  induction k with
  | zero => rw [sub_self]; exact Integer.of_int ⟨0,by simp⟩ a
  | succ k ih =>
    convert (h k).plus ih using 1
    ring

theorem periodic_step (hp : p.natDegree ≤ d)
    (h : ∀ i, Local a (val p t (i+a) - val p t i)) :
    ∀ i, Local a (val p t (i+1) - val p t i) := by
  induction d generalizing p with
  | zero =>
    intro i
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    simp only [val,eval_C,sub_self]
    exact Integer.of_int ⟨0,by simp⟩ _
  | succ d ih =>
    have hd := ih (diff_degree hp t) (by
      intro i
      rw [unit_diff,unit_diff,show i+a+1 = i+1+a by omega]
      convert (h (i+1)).minus (h i) using 1
      ring)
    intro i
    let z := val (diff p t) t i
    have hl (k : ℕ) : Local a (val (diff p t) t (i+k) - z) := by
      simpa [z,add_assoc] using chain (fun n => val (diff p t) t (i+n))
        (fun j => by simpa [add_assoc] using hd (i+j)) k
    have he := chain (fun n => val p t (i+n) - n*z) (a:=a) (by
      intro k
      have ht := hl k
      rw [unit_diff] at ht
      convert ht using 1
      dsimp only
      rw [← add_assoc,Nat.cast_add,Nat.cast_one]
      ring) a
    rw [← unit_diff]
    apply Local.cancel
    convert (h i).minus he using 1
    simp only [z,add_zero,Nat.cast_zero]
    ring

theorem integral_step (hp : p.natDegree ≤ d)
    (h : ∀ i, Integer (val p t (a*i))) :
    ∀ i, Local a (val p t i) := by
  induction d generalizing p with
  | zero =>
    intro i
    have hh := h 0
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)] at hh ⊢
    simp only [val,eval_C] at hh ⊢
    exact hh.of_int _
  | succ d ih =>
    have hd := ih (diff_degree hp (a*t)) (by
      intro i
      rw [val_diff,← Nat.mul_succ]
      exact (h (i+1)).minus (h i))
    simp_rw [val_diff] at hd
    intro i
    simpa using (chain _ (periodic_step hp hd) i).plus ((h 0).of_int a)

def Grid (p : ℝ[X]) (a : ℕ) := ∀ n : ℤ, Integer (p.eval (a*n))

theorem Grid.localized (h : Grid p a) (n : ℤ) : Local a (p.eval n) := by
  have he := integral_step (le_refl p.natDegree) (a:=a) (t:=n)
    (fun i => by simpa [val,mul_assoc] using h (i*n)) 1
  simpa [val] using he

theorem Grid.crt (h : Grid p a) (k : Grid p b) (hc : a.Coprime b) : Grid p 1 := by
  intro n
  simpa using (h.localized n).combine (k.localized n) hc
end
end Liouville.Tower.Priming
