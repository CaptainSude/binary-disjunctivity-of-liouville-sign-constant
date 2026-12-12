import Liouville.RigidSample
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

variable {B A : ℕ} {L : ℝ} {F : ℝ → ℝ}

theorem Grid.mult (h : Grid p a) (b : ℕ) : Grid p (a*b) := by
  intro n
  simpa [mul_assoc] using h (b*n)

theorem Grid.sub (hp : Grid p a) (hq : Grid q a) : Grid (p-q) a := by
  intro n
  rw [eval_sub]
  exact (hp n).minus (hq n)

def Weak (F : ℝ → ℝ) (x L : ℝ) (B d a : ℕ) :=
  ∃ p : ℝ[X], p.natDegree ≤ d ∧ Grid p a ∧
    ∀ t, |t-x| ≤ L → |F t - p.eval t| ≤ B

def Room (A B d : ℕ) (L : ℝ) := (A:ℝ)*A*(span d (2*B):ℝ) ≤ L

theorem Grid.gcd (hu : Grid p a) (hv : Grid p b) (ha : 0 < a) : Grid p (a.gcd b) := by
  let g := a.gcd b
  have hl := Nat.gcd_dvd_left a b
  have hr := Nat.gcd_dvd_right a b
  let q := p.comp (C (g:ℝ)*X)
  have h (m : ℕ) (hd : g ∣ m) (hw : Grid p m) : Grid q (m/g) := by
    intro n
    unfold q
    rw [eval_comp,eval_mul,eval_C,eval_X,← mul_assoc,← Nat.cast_mul,Nat.mul_div_cancel' hd]
    exact hw n
  have he := (h a hl hu).crt (h b hr hv)
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha))
  intro n
  simpa [q,g,eval_comp] using he n

theorem Weak.gcd (h : Weak F x L B d a) (k : Weak F x L B d b)
    (ha : 0 < a) (hb : 0 < b)
    (hs : Room A B d L) (h₁ : a ≤ A) (h₂ : b ≤ A) :
    Weak F x L B d (a.gcd b) := by
  obtain ⟨p,hp,hu,hf⟩ := h
  obtain ⟨q,hq,hv,hg⟩ := k
  have hd := (natDegree_sub_le p q).trans (max_le hp hq)
  have hm := (hu.mult b).sub (by rw [mul_comm]; exact hv.mult a : Grid q (a*b))
  have hr : (↑(a*b:ℕ):ℝ)*(span d (2*B):ℝ) ≤ L := by
    unfold Room at hs
    apply le_trans _ hs
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul h₁ h₂)
      (Nat.cast_nonneg _)
  have hh : Bounded (p-q) x L (2*B) := by
    intro t ht
    rw [eval_sub]
    push_cast
    rw [show p.eval t-q.eval t = (F t-q.eval t) - (F t-p.eval t) by ring]
    exact (abs_sub _ _).trans (by linarith [hg t ht,hf t ht])
  obtain ⟨z,_,_,hz⟩ := flat hd hm (mul_pos ha hb) hh hr
  have hx : Grid p b := by
    intro n
    have he := hz (b*n)
    rw [eval_sub] at he
    rw [sub_eq_iff_eq_add.mp he]
    exact Integer.plus ⟨z,rfl⟩ (hv n)
  exact ⟨p,hp,hu.gcd hx ha,hf⟩
end
end Liouville.Tower.Priming
