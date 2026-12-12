import Liouville.DirichletSaving
namespace Liouville.DirichletBounds
open Finset Filter Topology Spectrum Characters ArithmeticFunction Explicit
noncomputable section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

variable {P v x c : ℝ} {Q : Finset ℕ}

theorem segment (hp : 0 < P) (hl : P ≤ x) (hu : x ≤ 2*P) (hq : Full Q P) :
    ∑ p ∈ Q.filter (fun p : ℕ => (p:ℝ) < x), logTerm χ v p = thetaSum χ x v - thetaSum χ P v := by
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
    ∑ p ∈ Q, logTerm χ v p = thetaSum χ (2*P) v - thetaSum χ P v := by
  have h := segment χ (v := v) hp (by linarith : P ≤ 2*P) le_rfl hq
  rwa [filter_true_of_mem (fun p h => ((hq p).mp h).2.2)] at h

theorem unweight (hp : 1 < P) (hc : 0 < c) (hq : Full Q P)
    (he : ∀ x : ℝ, P ≤ x → x ≤ 2*P → ‖thetaSum χ x v‖ ≤ 2*x*Mellin.weight v + x*x^(-c)) :
    ‖∑ p ∈ Q, (χ p * twist p v)‖ ≤ 1/Real.log P * (8*P*(Mellin.weight v+P^(-c))) := by
  have h₀ : 0 < P := by linarith
  have hl := Real.log_pos hp
  have hw (p) (h : p ∈ Q) := Real.log_le_log h₀ ((hq p).mp h).2.1
  have hwgt : 0 ≤ Mellin.weight v := by unfold Mellin.weight; positivity
  have bound (x : ℝ) (ha : P ≤ x) (hb : x ≤ 2*P) :
      ‖thetaSum χ x v‖ ≤ 4*P*(Mellin.weight v+P^(-c)) := by
    have hd := Real.rpow_le_rpow_of_nonpos h₀ ha (neg_nonpos.mpr hc.le)
    have hx := h₀.trans_le ha
    have hg := mul_le_mul hb hd (by positivity : 0 ≤ x^(-c)) (by positivity)
    linarith only [he x ha hb,hg,mul_le_mul_of_nonneg_right hb hwgt,
      show 0 ≤ P*P^(-c) by positivity]
  have ht (x : ℝ) (ha : P ≤ x) (hb : x ≤ 2*P) :
      ‖thetaSum χ x v - thetaSum χ P v‖ ≤ 8*P*(Mellin.weight v+P^(-c)) := by
    apply (norm_sub_le _ _).trans
    have hh : P ≤ 2*P := by linarith
    linarith only [bound x ha hb,bound P le_rfl hh]
  have eq : ∑ p ∈ Q, (χ p * twist p v) = ∑ p ∈ Q, (1/Real.log p) • logTerm χ v p := by
    apply sum_congr rfl
    intro p h
    rw [logTerm,smul_smul,one_div_mul_cancel (hl.trans_le (hw p h)).ne',one_smul]
  rw [eq]
  apply abel (by positivity) (by positivity)
  · intro p h
    exact ⟨one_div_nonneg.mpr (hl.le.trans (hw p h)),one_div_le_one_div_of_le hl (hw p h)⟩
  · intro p h q _ hle
    exact one_div_le_one_div_of_le (hl.trans_le (hw p h))
      (Real.log_le_log (h₀.trans_le ((hq p).mp h).2.1) (by exact_mod_cast hle))
  · rw [full_sum χ h₀ hq]
    exact ht _ (by linarith) le_rfl
  intro q h
  obtain ⟨_,ha,hb⟩ := (hq q).mp h
  simpa only [Nat.cast_lt] using ((segment χ (v := v) h₀ ha hb.le hq).symm ▸
    ht q ha hb.le : ‖∑ p ∈ Q.filter (fun p : ℕ => (p:ℝ) < q), logTerm χ v p‖ ≤ _)

end
end Liouville.DirichletBounds
