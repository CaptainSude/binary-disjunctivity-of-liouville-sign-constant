import Liouville.Maximal

namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

def correct (a : Marks) : Marks := fun n j => if a n j = truth j then a n j else 0

theorem correct_exact (a : Marks) : ExactMarks (correct a) := by
  intro n j
  unfold correct
  split <;> simp_all

def errors (X : ℕ → ℕ) (a : Marks) (n : ℕ) := diff (X n) (a n) (correct a n)

variable {X : ℕ → ℕ}

theorem merge_errors (a b : Marks) {n : ℕ} (hp : 0 < mass (X n) ((X n)^2)) :
    errors X (combine a b) n ≤ errors X a n + errors X b n := by
  unfold errors diff
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  apply sum_control
  intro j
  dsimp only [combine,merge,correct]
  by_cases h : a n j = 0
  · simp [h,miss]
  · simp only [if_neg h]
    apply le_add_of_nonneg_right
    unfold miss
    split_ifs <;> norm_num

theorem diff_correct (a b : Marks) {n : ℕ} (hp : 0 < mass (X n) ((X n)^2)) :
    diff (X n) (a n) (correct b n) ≤
      2*cover (X n) (combine a b n) - cover (X n) (a n) - cover (X n) (b n)
      + errors X a n + errors X b n := by
  have step (j : ℕ) : miss (a n j) (correct b n j) ≤
      2*markedSite (combine a b n j) - markedSite (a n j) - markedSite (b n j)
        + miss (a n j) (correct a n j) + miss (b n j) (correct b n j) := by
    unfold combine merge markedSite correct miss
    split_ifs <;> first | norm_num1; done | grind
  unfold errors diff cover weightedSum
  rw [← mul_div_assoc,← sub_div,← sub_div,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  convert mul_le_mul_of_nonneg_left (step (i+1)) (by positivity : 0 ≤ 1/((i:ℝ)+1)) using 1
  ring

/-- The attainable limiting coverages for a fixed positive error budget. -/
def feasible (X : ℕ → ℕ) (δ : ℝ) : Set ℝ :=
  {c | ∃ a : Marks, PastApprox X a ∧ (∀ᶠ n in atTop, errors X a n ≤ δ) ∧
    Tendsto (fun n => cover (X n) (a n)) atTop (𝓝 c)}

def capacity (X : ℕ → ℕ) (δ : ℝ) := sSup (feasible X δ)
def ceiling (X : ℕ → ℕ) := sInf (Set.range (fun δ : Set.Ioi (0:ℝ) => capacity X δ.val))

namespace StableWindows
variable (S : StableWindows X)
include S

theorem feasible_bounded (δ : ℝ) : BddAbove (feasible X δ) := by
  refine ⟨1,?_⟩
  rintro _ ⟨a,_,_,ht⟩
  apply le_of_tendsto ht
  filter_upwards [S.positive] with n hn
  exact (cover_unit hn _).2

theorem honest_le (u : Honest X) {δ : ℝ} (hd : 0 < δ) :
    Honest.value S u ≤ capacity X δ := by
  refine le_csSup (S.feasible_bounded δ) ⟨u.tape,u.past,?_,Honest.tends S u⟩
  have he : correct u.tape = u.tape := by
    funext n j
    unfold correct
    rcases u.valid n j with h|h <;> simp [h]
  filter_upwards with n
  simp [errors,he,diff,weightedSum,miss,hd.le]

theorem ceiling_le {δ : ℝ} (hd : 0 < δ) : ceiling X ≤ capacity X δ := by
  apply csInf_le _ (show capacity X δ ∈ Set.range
    (fun t : Set.Ioi (0:ℝ) => capacity X t.val) from ⟨⟨δ,hd⟩,rfl⟩)
  refine ⟨Honest.value S (Honest.blank X),?_⟩
  rintro _ ⟨t,rfl⟩
  exact S.honest_le _ t.property

theorem choose_marks {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ a : Marks, PastApprox X a ∧ ∀ᶠ n in atTop,
      errors X a n ≤ δ ∧ ceiling X - ε < cover (X n) (a n) := by
  have hn : (feasible X δ).Nonempty := by
    refine ⟨0,(Honest.blank X).tape,(Honest.blank X).past,?_,?_⟩
    · filter_upwards with n
      simp [errors,Honest.blank,correct,diff,weightedSum,miss,hd.le]
    · simp [cover,Honest.blank,weightedSum,markedSite]
  obtain ⟨c,⟨a,ha,hb,hc⟩,hl⟩ := exists_lt_of_lt_csSup hn
    (show ceiling X - ε < capacity X δ from (sub_lt_self _ he).trans_le (S.ceiling_le hd))
  exact ⟨a,ha,hb.and ((tendsto_order.mp hc).1 _ hl)⟩

theorem cap_bound {δ : ℝ} (a : Marks) (ha : PastApprox X a)
    (hb : ∀ᶠ n in atTop, errors X a n ≤ δ) {b : ℝ} (h : capacity X δ < b) :
    ∀ᶠ n in atTop, cover (X n) (a n) < b := by
  obtain ⟨c,hc⟩ := S.limit ha
  have hl : c ≤ capacity X δ := le_csSup (S.feasible_bounded δ) ⟨a,ha,hb,hc⟩
  exact (tendsto_order.mp hc).2 _ (hl.trans_lt h)

omit S in
theorem tolerance (X : ℕ → ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ capacity X δ < ceiling X + ε := by
  letI : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1,by norm_num⟩⟩
  obtain ⟨_,⟨δ,rfl⟩,hd⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty (fun t : Set.Ioi (0:ℝ) => capacity X t.val))
    (show ceiling X < ceiling X + ε by linarith)
  exact ⟨δ.val,δ.property,hd⟩

end StableWindows

theorem past_closed {d : Marks} (S : StableWindows X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : Marks, PastApprox X u ∧
      ∀ᶠ n in atTop, diff (X n) (u n) (d n) ≤ ε) : PastApprox X d := by
  intro δ hd gap
  obtain ⟨u,hu,hv⟩ := h (δ/2) (by positivity)
  obtain ⟨k,f,hf⟩ := hu (δ/2) (by positivity) gap
  refine ⟨k,f,?_⟩
  filter_upwards [hv,hf,S.positive] with n hn hm hp
  have he (a b c : Label) : miss a c ≤ miss a b + miss b c := by
    unfold miss
    split_ifs <;> first | norm_num1; done | grind
  refine (sum_control (fun j => he (f (earlier 0 k gap j)) (u n j) (d n j))).trans ?_
  have ht := (div_le_iff₀ hp).mp hn
  linarith

end
end Liouville.Residues
