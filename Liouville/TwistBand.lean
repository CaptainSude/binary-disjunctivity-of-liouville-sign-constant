import Liouville.TwistFormula
namespace Liouville.Explicit
open Finset Filter Topology Spectrum
noncomputable section

def Full (Q : Finset ℕ) (P : ℝ) :=
  ∀ p : ℕ, p ∈ Q ↔ p.Prime ∧ P ≤ p ∧ (p:ℝ) < 2*P

variable {P v x c : ℝ} {Q : Finset ℕ}

theorem segment (hp : 0 < P) (hl : P ≤ x) (hu : x ≤ 2*P) (hq : Full Q P) :
    ∑ p ∈ Q.filter (fun p : ℕ => (p:ℝ) < x), term v p = theta x v - theta P v := by
  have hs : below P ⊆ below x := by
    intro p h
    rw [mem_below hp.le] at h
    exact (mem_below (hp.trans_le hl).le).mpr ⟨h.1,h.2.trans_le hl⟩
  have he : (Q.filter fun p : ℕ => (p:ℝ) < x) = below x \ below P := by
    ext p
    rw [mem_filter,hq,mem_sdiff,mem_below hp.le,mem_below (hp.trans_le hl).le]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,fun u => h.1.2.1.not_gt u.2⟩,fun h =>
      ⟨⟨h.1.1,le_of_not_gt fun u => h.2 ⟨h.1.1,u⟩,h.1.2.trans_le hu⟩,h.1.2⟩⟩
  rw [he,sum_sdiff_eq_sub hs]
  rfl

theorem full_sum (hp : 0 < P) (hq : Full Q P) :
    ∑ p ∈ Q, term v p = theta (2*P) v - theta P v := by
  have h := segment (v := v) hp (by linarith : P ≤ 2*P) le_rfl hq
  rwa [filter_true_of_mem (fun p h => ((hq p).mp h).2.2)] at h

theorem unweight (hp : 1 < P) (hc : 0 < c) (hq : Full Q P)
    (he : ∀ x : ℝ, P ≤ x → x ≤ 2*P → ‖theta x v - main x v‖ ≤ x*x^(-c)) :
    ‖∑ p ∈ Q, twist p v‖ ≤ 1/Real.log P * (8*P*(1/(1+|v|)+P^(-c))) := by
  have h₀ : 0 < P := by linarith
  have hl := Real.log_pos hp
  have hw (p) (h : p ∈ Q) := Real.log_le_log h₀ ((hq p).mp h).2.1
  have ht (x : ℝ) (ha : P ≤ x) (hb : x ≤ 2*P) :
      ‖theta x v - theta P v‖ ≤ 8*P*(1/(1+|v|)+P^(-c)) := by
    apply (norm_sub_le _ _).trans
    have hh : P ≤ 2*P := by linarith
    linarith only [prefix_bound h₀ ha hb hc (he x ha hb),prefix_bound h₀ le_rfl hh hc (he P le_rfl hh)]
  have eq : ∑ p ∈ Q, twist p v = ∑ p ∈ Q, (1/Real.log p) • term v p := by
    apply sum_congr rfl
    intro p h
    rw [term,smul_smul,one_div_mul_cancel (hl.trans_le (hw p h)).ne',one_smul]
  rw [eq]
  apply abel (by positivity) (by positivity)
  · intro p h
    exact ⟨one_div_nonneg.mpr (hl.le.trans (hw p h)),one_div_le_one_div_of_le hl (hw p h)⟩
  · intro p h q _ hle
    exact one_div_le_one_div_of_le (hl.trans_le (hw p h))
      (Real.log_le_log (h₀.trans_le ((hq p).mp h).2.1) (by exact_mod_cast hle))
  · rw [full_sum h₀ hq]
    exact ht _ (by linarith) le_rfl
  intro q h
  obtain ⟨_,ha,hb⟩ := (hq q).mp h
  simpa only [Nat.cast_lt] using ((segment (v := v) h₀ ha hb.le hq).symm ▸
    ht q ha hb.le : ‖∑ p ∈ Q.filter (fun p : ℕ => (p:ℝ) < q), term v p‖ ≤ _)

end
end Liouville.Explicit
