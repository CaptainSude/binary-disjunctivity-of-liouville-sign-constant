import Liouville.SieveSelection
namespace Liouville.Sieve
open Finset Sliding Fit
noncomputable section

theorem enough {X H M : ℕ} {P : Finset ℕ} {η δ : ℝ} (hx : 0 < X) (he : 0 < η) (hd : 0 < δ)
    (hs : δ*X ≤ M*(H:ℝ)) (hp : P.card ≤ X) (hm : 60/(η*δ)^2 < mass P) :
    largeMass P X H M η := by
  unfold largeMass
  have hu : (3*(X:ℝ))*(3*X+2*(P.card:ℝ)) ≤ 15*(X:ℝ)^2 := by
    have hc : (P.card:ℝ) ≤ X := by exact_mod_cast hp
    nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) X)]
  have ht : η*δ*X/2 ≤ η*H*M/2 := by linarith [mul_le_mul_of_nonneg_left hs he.le]
  push_cast
  apply hu.trans_lt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) (mass_nonneg P))
  have hh := (div_lt_iff₀ (by positivity)).mp hm
  linarith only [mul_lt_mul_of_pos_right hh (by positivity : 0 < (X:ℝ)^2)]

theorem divided {p : ℕ} (hp : 0 < p) (x H : ℕ) :
    ((Ioc x (x+H)).filter fun t => p ∣ t) =
      (Ioc (x/p) ((x+H)/p)).image (fun n => p*n) := by
  ext t
  constructor
  · intro ht
    obtain ⟨h,⟨j,rfl⟩⟩ := mem_filter.mp ht
    rw [mem_Ioc,Nat.mul_comm] at h
    exact mem_image.mpr ⟨j,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr h.1,
      (Nat.le_div_iff_mul_le hp).mpr h.2⟩,rfl⟩
  intro ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
  refine mem_filter.mpr ⟨?_,dvd_mul_right _ _⟩
  rw [Nat.mul_comm]
  exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mp hl,(Nat.le_div_iff_mul_le hp).mp hu⟩

namespace Packet
variable {S : Finset ℕ} {η : ℝ} (D : Packet S η)

def down (x p : ℕ) :=
  ∑ n ∈ Ioc (x/p) ((x+D.H)/p), sign n * D.row x (p*n-(x+1))

theorem down_score (x : ℕ) {p : ℕ} (hp : p.Prime) : score D.H D.f x p = |D.down x p| := by
  unfold score down
  simp only [mark,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [divided hp.pos,sum_image (mul_right_injective₀ hp.ne_zero).injOn]
  conv_rhs => rw [← abs_neg,← sum_neg_distrib]
  apply congrArg abs
  apply sum_congr rfl
  intro n hn
  have hpos := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
  rw [f,sign_prime_mul hp hpos.ne',neg_mul]

theorem selected_corr {a : ℕ × ℕ} (ha : a ∈ D.selected) :
    η/4*D.H*(1/(a.2:ℝ)) < |D.down a.1 a.2| := by
  obtain ⟨hm,hh⟩ := mem_filter.mp ha
  have hp := D.primes a.2 (mem_biUnion.mpr ⟨D.chosen,D.chosen_mem,(mem_product.mp hm).2⟩)
  exact hh.trans_eq (D.down_score a.1 hp)

end Packet
end
end Liouville.Sieve
