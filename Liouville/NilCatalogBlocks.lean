import Liouville.NilCatalogGraph
namespace Liouville.Sliding
open Finset Filter Fit
noncomputable section

namespace Maximum

/-- Start at the left endpoint and take consecutive blocks of length m.
Only the final incomplete block uses the trivial estimate. -/
theorem blocks {u : ℕ → ℝ} {m : ℕ} {ε : ℝ} (hm : 0 < m) (he : 0 ≤ ε)
    (hu : ∀ i, |u i| ≤ 1) (a b : ℕ) (hab : a ≤ b)
    (hs : ∀ t, a ≤ t → t+m ≤ b → |∑ i ∈ Ico t (t+m), u i| ≤ ε*m) :
    |∑ i ∈ Ico a b, u i| ≤ ε*((b-a:ℕ):ℝ) + m := by
  by_cases h : a+m ≤ b
  · have ih := blocks hm he hu (a+m) b h
      (fun t ht => hs t ((Nat.le_add_right a m).trans ht))
    rw [← sum_Ico_consecutive _ (Nat.le_add_right a m) h]
    apply (abs_add_le _ _).trans
    apply (add_le_add (hs a le_rfl h) ih).trans
    rw [show b-a = m+(b-(a+m)) by omega,Nat.cast_add]
    exact le_of_eq (by ring)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => hu i)).trans
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (by omega : b-a ≤ m)).trans
    (le_add_of_nonneg_left (by positivity))
termination_by b-a

theorem hit {F G : Set Row} (hu : ∀ f ∈ F, ∀ i, |f i| ≤ 1)
    (ht : ∀ f ∈ F, ∀ t : ℕ, (fun i => f (t+i)) ∈ G)
    {η : ℝ} (he : 0 < η) {H m x : ℕ} (hm : 0 < m) (hl : (m:ℝ) ≤ η/2*H)
    (h : ∃ f ∈ F, ∃ a b : ℕ, a ≤ b ∧ b ≤ H ∧ η*H < |∑ i ∈ Ico a b, sign (x+1+i)*f i|) :
    ∃ y, x ≤ y ∧ y ≤ x+H ∧ Hit G m (η/2) y := by
  obtain ⟨f,hf,a,b,hab,hb,hb'⟩ := h
  by_contra! hn
  have hs (t : ℕ) (_ : a ≤ t) (htb : t+m ≤ b) :
      |∑ i ∈ Ico t (t+m), sign (x+1+i)*f i| ≤ η/2*m := by
    by_contra! hg
    apply hn (x+t) (by omega) (by omega)
    refine ⟨_,ht f hf t,?_⟩
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at hg
    have eq (i : ℕ) : x+t+1+i = x+1+(t+i) := by omega
    simpa only [localSum,eq] using hg
  have hv (i : ℕ) : |sign (x+1+i)*f i| ≤ 1 := by
    rw [abs_mul,Residues.sign_abs,one_mul]
    exact hu f hf i
  have hb'' := blocks hm (half_pos he).le hv a b hab hs
  have hc : ((b-a:ℕ):ℝ) ≤ H := by exact_mod_cast (by omega : b-a ≤ H)
  linarith only [hb',hb'',hl,mul_le_mul_of_nonneg_left hc he.le]
end Maximum
end
end Liouville.Sliding
