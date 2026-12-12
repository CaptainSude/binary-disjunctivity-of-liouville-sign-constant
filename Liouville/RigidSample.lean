import Liouville.RigidCRT
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

variable {B : ℕ} {L : ℝ}

def span (d B : ℕ) := (2*B+1)*d+1

theorem find_many {ι : Type} (S : Finset ι) (z : ι → ℤ) (h : S.card = span d B)
    (hz : ∀ i ∈ S, -(B:ℤ) ≤ z i ∧ z i ≤ B) :
    ∃ k : ℤ, -(B:ℤ) ≤ k ∧ k ≤ B ∧ d < (S.filter (fun i => z i = k)).card := by
  let T := Icc (-(B:ℤ)) (B:ℤ)
  have he : T.card = 2*B+1 := by rw [Int.card_Icc]; omega
  by_contra! hf
  have hs := sum_card_fiberwise_eq_card_filter S T z
  rw [filter_true_of_mem (fun i hi => mem_Icc.mpr (hz i hi)),h] at hs
  have ht := sum_le_sum (s:=T) (fun k hk => hf k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  rw [hs,sum_const,smul_eq_mul,he] at ht
  exact (Nat.not_succ_le_self _) ht

def Bounded (p : ℝ[X]) (x L : ℝ) (B : ℕ) :=
  ∀ y, |y-x| ≤ L → |p.eval y| ≤ B

theorem flat (hp : p.natDegree ≤ d) (h : Grid p a) (ha : 0 < a)
    (hb : Bounded p x L B) (hl : (a:ℝ)*(span d B:ℝ) ≤ L) :
    ∃ k : ℤ, -(B:ℤ) ≤ k ∧ k ≤ B ∧ ∀ t, p.eval t = k := by
  let m := ⌈x/a⌉
  let φ (i : ℕ) := (a:ℝ)*((m+i:ℤ):ℝ)
  have hi : Function.Injective φ := by
    intro i j hij
    have he := mul_left_cancel₀ (by positivity : (a:ℝ) ≠ 0) hij
    exact Int.ofNat_injective (add_left_cancel (Int.cast_injective he))
  choose z hz using fun i : ℕ => h (m+i)
  have he (i : ℕ) (hu : i ∈ range (span d B)) : -(B:ℤ) ≤ z i ∧ z i ≤ B := by
    have hm := (div_le_iff₀ (by positivity : 0 < (a:ℝ))).mp (Int.le_ceil (x/a))
    have hn := (Int.ceil_lt_add_one (x/a))
    have hr : (m:ℝ)*a < x+a := by
      have hj := mul_lt_mul_of_pos_right hn (by positivity : (0:ℝ)<a)
      rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at hj
      exact hj
    have hs : (i:ℝ)+1 ≤ (span d B:ℝ) := by exact_mod_cast mem_range.mp hu
    have hh := hb (φ i) (by
      apply abs_le.mpr
      unfold φ
      push_cast
      change x ≤ (m:ℝ)*a at hm
      have hL := (show 0 ≤ (a:ℝ)*span d B by positivity).trans hl
      constructor <;> linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) a),
        show 0 ≤ (a:ℝ)*i by positivity])
    unfold φ at hh
    rw [hz] at hh
    exact_mod_cast abs_le.mp hh
  obtain ⟨k,h₁,h₂,hk⟩ := find_many _ z (card_range _) he
  let U := (range (span d B)).filter (fun i => z i = k)
  have hg : p-C (k:ℝ) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (ι:=↥U)
      (hi.comp Subtype.val_injective)
    · intro i
      simp only [Function.comp_apply,eval_sub,eval_C,φ,hz,(mem_filter.mp i.property).2,sub_self]
    rw [Fintype.card_coe]
    exact (natDegree_sub_le _ _).trans_lt
      ((max_le hp (by simp : (C (k:ℝ)).natDegree ≤ d)).trans_lt hk)
  exact ⟨k,h₁,h₂,by intro t; rw [sub_eq_zero.mp hg,eval_C]⟩
end
end Liouville.Tower.Priming
