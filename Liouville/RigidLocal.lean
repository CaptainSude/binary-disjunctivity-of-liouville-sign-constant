import Liouville.TowerCluster
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

def Integer (x : ℝ) := ∃ z : ℤ, x = z
def Local (a : ℕ) (x : ℝ) := ∃ e : ℕ, Integer ((a:ℝ)^e*x)

theorem Integer.plus (h : Integer x) (k : Integer y) : Integer (x+y) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,by simp⟩

theorem Integer.mul (h : Integer x) (i : ℤ) : Integer ((i:ℝ)*x) := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨i*j,by simp⟩

theorem Integer.minus (h : Integer x) (k : Integer y) : Integer (x-y) := by
  simpa [sub_eq_add_neg] using h.plus (k.mul (-1))

theorem Integer.of_int (h : Integer x) (a : ℕ) : Local a x :=
  ⟨0,by simpa using h⟩

theorem Local.plus (h : Local a x) (k : Local a y) : Local a (x+y) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨i+j,?_⟩
  have ht := (hi.mul ((a:ℤ)^j)).plus (hj.mul ((a:ℤ)^i))
  push_cast at ht
  convert ht using 1
  ring

theorem Local.mul (h : Local a x) (i : ℤ) : Local a ((i:ℝ)*x) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,by rw [mul_left_comm]; exact hj.mul i⟩

theorem Local.minus (h : Local a x) (k : Local a y) : Local a (x-y) := by
  simpa [sub_eq_add_neg] using h.plus (k.mul (-1))

theorem Local.cancel (h : Local a (a*x)) : Local a x := by
  obtain ⟨e,he⟩ := h
  exact ⟨e+1,by rw [pow_succ,mul_assoc]; exact he⟩

theorem Local.combine (h : Local a x) (k : Local b x) (hc : a.Coprime b) : Integer x := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  obtain ⟨u,v,he⟩ := (hc.pow i j).isCoprime
  have hw : (u:ℝ)*a^i+(v:ℝ)*b^j=1 := by exact_mod_cast he
  convert (hi.mul u).plus (hj.mul v) using 1
  linear_combination -x * hw

def diff (p : ℝ[X]) (t : ℝ) := p.comp (X+C t) - p

theorem diff_eval : (diff p t).eval x = p.eval (x+t) - p.eval x := by
  simp [diff,eval_comp]

theorem diff_degree (hp : p.natDegree ≤ d+1) (t : ℝ) : (diff p t).natDegree ≤ d := by
  by_cases h : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h]
    simp [diff]
  have h₁ : p ≠ 0 := by rintro rfl; simp at h
  have h₂ : (p.comp (X+C t)).natDegree = p.natDegree := by simp [natDegree_comp]
  have h₃ : p.comp (X+C t) ≠ 0 := by intro h₀; simp [h₀] at h₂; omega
  have h₄ : (p.comp (X+C t)).degree = p.degree := by
    rw [degree_eq_natDegree h₃,h₂,degree_eq_natDegree h₁]
  have h₅ := degree_sub_lt h₄ h₃ (by rw [leadingCoeff_comp (by simp)]; simp)
  rw [h₄] at h₅
  by_cases he : diff p t = 0
  · simp [he]
  exact Nat.le_of_lt_succ (((natDegree_lt_natDegree_iff he).mpr h₅).trans_le hp)
end
end Liouville.Tower.Priming
