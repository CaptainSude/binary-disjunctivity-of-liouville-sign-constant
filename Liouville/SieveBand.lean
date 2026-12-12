import Liouville.SieveWindows
namespace Liouville.Sieve
open Finset Sliding
noncomputable section

variable {X H : ℕ} {f : ℕ → ℕ → ℝ} {P S : Finset ℕ} {η : ℝ}

def largeMass (P : Finset ℕ) (X H M : ℕ) (η : ℝ) :=
  ((3*X:ℕ):ℝ)*(((3*X:ℕ):ℝ)+2*(P.card:ℝ)) < mass P*(η*H*M/2)^2

theorem weighted (hs : Spaced X H S) (hh : H ≤ X) (he : 0 < η)
    (hf : ∀ x ∈ S, ∀ t ∈ Ioc x (x+H), |f x t| ≤ 1)
    (hc : ∀ x ∈ S, η*H ≤ |∑ t ∈ Ioc x (x+H), f x t|)
    (hp : ∀ p ∈ P, Nat.Prime p) (hb : largeMass P X H S.card η) :
    mass P*(η*H*S.card/2) < ∑ p ∈ P, ∑ x ∈ S, score H f x p := by
  unfold largeMass at hb
  have hm : 0 < mass P := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (η*H*S.card/2))
    exact (not_lt_of_ge (by positivity)) (hb.trans_le this)
  have hd := deviation hp (3*X)
  have ht : (∑ t ∈ Ioc 0 (3*X), |weight P t-mass P|)^2 < (mass P*(η*H*S.card/2))^2 := by
    linarith only [hd,mul_lt_mul_of_pos_right hb hm]
  have hu : (∑ t ∈ Ioc 0 (3*X), |weight P t-mass P|) < mass P*(η*H*S.card/2) := by
    by_contra! hg
    exact ht.not_ge (pow_le_pow_left₀ (by positivity) hg 2)
  linarith only [hu,window_total hs hh hf hc P]

def Good (S Q : Finset ℕ) (H : ℕ) (f : ℕ → ℕ → ℝ) (η : ℝ) :=
  (S ×ˢ Q).filter fun a => η/4*H*(1/(a.2:ℝ)) < score H f a.1 a.2

theorem good_count {R : ℝ} (hr : 0 < R) (hh : 0 < H) (he : 0 < η)
    (hf : ∀ x ∈ S, ∀ t ∈ Ioc x (x+H), |f x t| ≤ 1)
    (hp : ∀ p ∈ P, R ≤ p ∧ (p:ℝ) ≤ 2*R ∧ p ≤ H)
    (hb : mass P*(η*H*S.card/2) < ∑ p ∈ P, ∑ x ∈ S, score H f x p) :
    η/16*S.card*P.card < ((Good S P H f η).card:ℝ) := by
  let V := Good S P H f η
  have hu (a : ℕ × ℕ) (ha : a ∈ S ×ˢ P) :
      score H f a.1 a.2 ≤ η/4*H*(1/(a.2:ℝ)) +
        2*H*(1/R)*(if a ∈ V then 1 else 0) := by
    obtain ⟨hx,hp'⟩ := mem_product.mp ha
    obtain ⟨hl,_,ht⟩ := hp _ hp'
    split
    · rw [mul_one]
      apply le_add_of_nonneg_of_le (by positivity)
      apply (score_upper (Nat.cast_pos.mp (hr.trans_le hl)) ht (hf _ hx)).trans
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hr hl) (by positivity)
    next hn =>
      rw [mul_zero,add_zero]
      exact le_of_not_gt fun ht' => hn (mem_filter.mpr ⟨ha,ht'⟩)
  have hv := sum_le_sum hu
  have hi : ((S ×ˢ P).filter fun a => a ∈ V) = V :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [sum_product,sum_comm,sum_add_distrib,← mul_sum,← mul_sum,sum_boole,hi,sum_product] at hv
  simp only [sum_const,nsmul_eq_mul] at hv
  have hl := sum_le_sum (s := P) fun p h => one_div_le_one_div_of_le
    (hr.trans_le (hp _ h).1) (hp _ h).2.1
  rw [sum_const,nsmul_eq_mul] at hl
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*(H:ℝ)*(1/R))
  change _ < 2*(H:ℝ)*(1/R)*V.card
  unfold mass at hb
  rw [show (1:ℝ)/(2*R) = 1/R/2 by ring] at hl
  linarith only [hb,hv,mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ η*(H:ℝ)*S.card)]

end
end Liouville.Sieve
