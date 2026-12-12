import Liouville.History

namespace Liouville.Residues
noncomputable section
open Finset
variable {X Y : ℕ} {U V T : Type} [Fintype U] [Fintype V] [Fintype T]

def joinWords (u : ℕ → U) (v : ℕ → V) := fun n => (u n,v n)

theorem push_law (h : 0 < mass X Y) (w : ℕ → T) (f : T → U) (g : U → ℝ) :
    ∑ x, law X Y w x * g (f x) = ∑ y, law X Y (f ∘ w) y * g y := by
  apply mul_left_cancel₀ h.ne'
  rw [← group_words X Y w h (fun x => g (f x)), ← group_words X Y (f ∘ w) h g]
  rfl

theorem law_fst (h : 0 < mass X Y) (u : ℕ → U) (v : ℕ → V) (a : U) :
    ∑ b, law X Y (joinWords u v) (a,b) = law X Y u a := by
  classical
  have e := push_law h (joinWords u v) Prod.fst (fun x => if x = a then 1 else 0)
  rw [Fintype.sum_prod_type] at e
  simpa [mul_ite, ← ite_sum_zero,Function.comp_def,joinWords] using e

omit [Fintype U] [Fintype T] in
theorem law_project (h : 0 < mass X Y) (w : ℕ → T) (f : T → U) (z : T) :
    law X Y w z ≤ law X Y (f ∘ w) (f z) := by
  unfold law weightedSum
  apply div_le_div_of_nonneg_right _ h.le
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [Function.comp_apply]
  split_ifs with hz hf hf
  · exact le_rfl
  · exact (hf (congrArg f hz)).elim
  · norm_num
  · exact le_rfl

theorem entropy_project (h : 0 < mass X Y) (w : ℕ → T) (f : T → U) :
    entropy X Y (f ∘ w) ≤ entropy X Y w := by
  unfold entropy
  rw [← push_law h w f (fun a => -Real.log (law X Y (f ∘ w) a))]
  apply sum_le_sum
  intro z _
  rcases (law_nonneg X Y w h z).eq_or_lt with hz|hz
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hz (law_project h w f z))) hz.le

theorem conditional_sum (h : 0 < mass X Y) (w : ℕ → T) (f : T → U) (g : T → V) :
    entropy X Y (joinWords (f ∘ w) (g ∘ w)) - entropy X Y (f ∘ w) =
    ∑ x, law X Y w x * (Real.log (law X Y (f ∘ w) (f x)) -
      Real.log (law X Y (joinWords (f ∘ w) (g ∘ w)) (f x,g x))) := by
  let j := fun x => (f x,g x)
  change entropy X Y (j ∘ w) - _ = _
  unfold entropy
  rw [← push_law h w j (fun a => -Real.log (law X Y (j ∘ w) a)),
    ← push_law h w f (fun a => -Real.log (law X Y (f ∘ w) a)),← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_sub,neg_sub_neg]
  rfl

private theorem cost_diff {p a b c : ℝ} (hp : 0 ≤ p) (ha : p ≤ a) (hb : p ≤ b)
    (hc : p ≤ c) :
    p * (Real.log a - Real.log p) - p * (Real.log c - Real.log b) ≤ a*b/c - p := by
  rcases hp.eq_or_lt with hz|hz
  · subst p
    simp only [zero_mul,sub_zero]
    exact div_nonneg (mul_nonneg ha hb) hc
  have h1 := hz.trans_le ha
  have h2 := hz.trans_le hb
  have h3 := hz.trans_le hc
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < a*b/c/p by positivity)) hp
  rw [Real.log_div (by positivity) hz.ne',Real.log_div (by positivity) h3.ne',
    Real.log_mul h1.ne' h2.ne',mul_sub p (a*b/c/p),mul_div_cancel₀ _ hz.ne'] at h
  linarith

/-- Forgetting part of the conditioning word cannot decrease the
conditional entropy of the next symbol. -/
theorem forget (h : 0 < mass X Y) (u : ℕ → U) (v : ℕ → V) (f : U → T) :
    entropy X Y (joinWords u v) - entropy X Y u ≤
      entropy X Y (joinWords (f ∘ u) v) - entropy X Y (f ∘ u) := by
  let w := joinWords u v
  let a := law X Y u
  let b := law X Y (joinWords (f ∘ u) v)
  let c := law X Y (f ∘ u)
  let q := fun x : U × V => a x.1 * b (f x.1,x.2) / c (f x.1)
  have hq : ∑ x, q x ≤ 1 := by
    rw [Fintype.sum_prod_type,← law_total X Y u h]
    apply sum_le_sum
    intro i _
    change ∑ j, a i * b (f i,j) / c (f i) ≤ a i
    rw [← sum_div,← mul_sum]
    unfold b
    rw [law_fst h]
    change a i * c (f i) / c (f i) ≤ a i
    by_cases hc : c (f i) = 0
    · rw [hc,div_zero]
      exact law_nonneg X Y u h i
    · exact (mul_div_cancel_right₀ _ hc).le
  have hl := conditional_sum h w Prod.fst Prod.snd
  have hr := conditional_sum h w (f ∘ Prod.fst) Prod.snd
  change entropy X Y (joinWords (Prod.fst ∘ w) (Prod.snd ∘ w)) -
      entropy X Y (Prod.fst ∘ w) ≤ entropy X Y (joinWords ((f ∘ Prod.fst) ∘ w)
      (Prod.snd ∘ w)) - entropy X Y ((f ∘ Prod.fst) ∘ w)
  rw [hl,hr,← sub_nonpos,← sum_sub_distrib]
  have hh : ∑ x, (q x - law X Y w x) ≤ 0 := by
    rw [sum_sub_distrib,law_total X Y w h]
    linarith
  refine le_trans (sum_le_sum ?_) hh
  intro x _
  exact cost_diff (law_nonneg X Y w h x) (law_project h w Prod.fst x)
    (law_project h w (fun y => (f y.1,y.2)) x) (law_project h w (f ∘ Prod.fst) x)

def tailSigns (l : ℕ) (w : Signs (l+1)) : Signs l := fun i => w i.succ

theorem tail_history (b l : ℕ) :
    tailSigns l ∘ history b (l+1) = history b l := by
  funext n i
  change bit (n+b+(i.val+1)-(l+1+1)) = bit (n+b+i.val-(l+1))
  congr 1
  omega

theorem tail_earlier (b p l : ℕ) :
    tailSigns p ∘ earlier b (p+1) l = earlier b p l := by
  funext n i
  change bit (n+b+(i.val+1)-(p+1+l+1)) = bit (n+b+i.val-(p+l+1))
  congr 1
  omega

theorem entropy_join_history (X Y b p l : ℕ) :
    entropy X Y (joinWords (earlier b p l) (history b l)) =
    entropy X Y (history b (p+l)) := by
  rw [← entropy_equiv (cut p l) X Y (history b (p+l)),cut_history]
  rfl

theorem history_step (h : 0 < mass X Y) (b l : ℕ) :
    entropy X Y (history b l) ≤ entropy X Y (history b (l+1)) := by
  simpa only [tail_history] using entropy_project h (history b (l+1)) (tailSigns l)

theorem history_forget (h : 0 < mass X Y) (b p : ℕ) :
    entropy X Y (history b (p+1+1)) - entropy X Y (earlier b (p+1) 1) ≤
    entropy X Y (history b (p+1)) - entropy X Y (earlier b p 1) := by
  simpa only [tail_earlier,entropy_join_history] using
    forget h (earlier b (p+1) 1) (history b 1) (tailSigns p)

end
end Liouville.Residues
