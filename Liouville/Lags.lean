import Liouville.Residual
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

theorem mean_mono {x : ℕ} (hp : 0 < mass x (x^2)) {f g : ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → f j ≤ g j) : meanOn x f ≤ meanOn x g := by
  apply div_le_div_of_nonneg_right _ hp.le
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (h _ (by omega)) (by positivity)

theorem mean_abs {x : ℕ} (hp : 0 < mass x (x^2)) (f : ℕ → ℝ) :
    |meanOn x f| ≤ meanOn x (fun j => |f j|) := by
  unfold meanOn weightedSum
  rw [abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/((j:ℝ)+1))]

theorem mean_add (x : ℕ) (f g : ℕ → ℝ) :
    meanOn x (fun j => f j + g j) = meanOn x f + meanOn x g := by
  simp only [meanOn,weightedSum,mul_add,sum_add_distrib,add_div]

theorem mean_sub (x : ℕ) (f g : ℕ → ℝ) :
    meanOn x (fun j => f j - g j) = meanOn x f - meanOn x g := by
  simp only [meanOn,weightedSum,mul_sub,sum_sub_distrib,sub_div]

theorem mean_const {x : ℕ} (hp : 0 < mass x (x^2)) (c : ℝ) :
    meanOn x (fun _ => c) = c := by
  unfold meanOn weightedSum
  rw [← sum_mul,div_eq_iff hp.ne',mul_comm]
  rfl

theorem mean_mul (x : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    meanOn x (fun j => c * f j) = c * meanOn x f := by
  unfold meanOn weightedSum
  rw [← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

variable {X : ℕ → ℕ}

theorem uniform_shift (hx : Tendsto X atTop atTop) (l : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : ℕ → ℝ, (∀ j, |f j| ≤ 1) →
      |meanOn (X n) (fun j => f (j+l)) - meanOn (X n) f| < ε := by
  have ht : Tendsto (fun n => 1/((X n:ℝ)+1) * ((2*l:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hx).mul_const ((2*l:ℕ):ℝ)
  filter_upwards [hx.eventually (eventually_ge_atTop 2),
    (tendsto_order.mp ht).2 (ε/2) (by positivity)] with n hn h
  intro f hf
  have hm := harm_lower hn
  have hp : 0 < mass (X n) ((X n)^2) := by linarith
  unfold meanOn
  rw [← sub_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact (shift_bound f hf _ _ l).trans_lt
    (h.trans_le (by linarith [mul_le_mul_of_nonneg_left hm he.le]))

def trunc (v : ℝ) := max 0 (min v 1)

theorem trunc_unit (v : ℝ) : trunc v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem trunc_diff (v : ℝ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    |trunc v - a| ≤ |v-a| := by
  unfold trunc
  simp only [max_def,min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [ha.1,ha.2,le_abs_self (v-a),neg_le_abs (v-a)]

namespace Predictor

def delayed (P : Predictor 0) {l t g : ℕ} (_h : t+g < l) : Predictor g where
  k := P.k + (l-t-g)
  read z := (if z ⟨P.k,by omega⟩ = 0 then 1 else 0) -
    trunc (P.read (fun i => z ⟨i.val,by omega⟩))

theorem delayed_bound (P : Predictor 0) {l t g : ℕ} (h : t+g < l) (j : ℕ) :
    |(P.delayed h).run j| ≤ 1 := by
  dsimp only [run,delayed]
  generalize P.read _ = v
  have hv := trunc_unit v
  split <;> rw [abs_le] <;> constructor <;> linarith [hv.1,hv.2]

theorem delayed_run (P : Predictor 0) {l t g : ℕ} (h : t+g < l) {j : ℕ} (hj : 1 ≤ j) :
    (P.delayed h).run (j+l) = plus (j+t) - trunc (P.run (j+t)) := by
  dsimp only [run,delayed,earlier]
  rw [← current_eq 0 (show 1 ≤ j+t by omega)]
  dsimp only [currentPlus,history,Fin.last]
  congr 1
  · rw [show j+l+0+P.k-(P.k+(l-t-g)+g+1) = j+t+1+0-(0+1+1) by omega]
  · apply congrArg trunc
    apply congrArg P.read
    funext i
    congr 1
    omega

def times {g : ℕ} (P Q : Predictor g) : Predictor g where
  k := P.k+Q.k
  read z := P.read (suffix _ (by omega) z) * Q.read (suffix _ (by omega) z)

theorem times_run {g : ℕ} (P Q : Predictor g) (j : ℕ) :
    (P.times Q).run j = P.run j * Q.run j := by simp only [run,times,suffix_read]

end Predictor

namespace RemoteBias
variable {S : StableWindows X} (B : RemoteBias S)

def R (n j : ℕ) := plus j - B.A n j

theorem bound_R (n j : ℕ) : |B.R n j| ≤ 1 := by
  have h := B.unit n j
  unfold R plus
  split <;> rw [abs_le] <;> constructor <;> linarith [h.1,h.2]

theorem l1 {ε : ℝ} (he : 0 < ε) : ∃ P : Predictor 0, ∀ᶠ n in atTop,
    meanOn (X n) (fun j => |trunc (P.run j) - B.A n j|) < ε := by
  obtain ⟨P,hP⟩ := B.approximate (ε^2/2) (by positivity) 0
  refine ⟨P,?_⟩
  filter_upwards [S.positive,hP] with n hn hp
  have h : ε * meanOn (X n) (fun j => |trunc (P.run j) - B.A n j|) ≤
      squareGap (X n) P.run (B.A n) + ε^2/4 := by
    unfold squareGap
    rw [← mean_mul,← mean_const hn (ε^2/4),← mean_add]
    apply mean_mono hn
    intro j _
    refine (mul_le_mul_of_nonneg_left (trunc_diff _ (B.unit n j)) he.le).trans ?_
    nlinarith [sq_nonneg (|P.run j - B.A n j| - ε/2),sq_abs (P.run j - B.A n j)]
  apply lt_of_mul_lt_mul_left _ he.le
  nlinarith

theorem earlier_factor {l t g : ℕ} (h : t+g < l) {ε : ℝ} (he : 0 < ε) :
    ∃ P : Predictor g, (∀ j, |P.run j| ≤ 1) ∧ ∀ᶠ n in atTop,
      meanOn (X n) (fun j => |B.R n (j+t) - P.run (j+l)|) < ε := by
  obtain ⟨P,hP⟩ := B.l1 (show 0 < ε/2 by positivity)
  refine ⟨P.delayed h,P.delayed_bound h,?_⟩
  filter_upwards [S.positive,hP,uniform_shift S.grow t (show 0 < ε/2 by positivity)]
    with n hn hp hs
  let f := fun j => |trunc (P.run j) - B.A n j|
  have hf (j) : |f j| ≤ 1 := by
    have hu := trunc_unit (P.run j)
    have hv := B.unit n j
    unfold f
    rw [abs_abs,abs_le]
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have hh := hs f hf
  refine lt_of_le_of_lt (mean_mono hn (g := fun j => f (j+t)) ?_) ?_
  · intro j hj
    rw [P.delayed_run h hj]
    simp only [R,f,sub_sub_sub_cancel_left,le_refl]
  · change meanOn (X n) f < ε/2 at hp
    linarith [(abs_lt.mp hh).2]

end RemoteBias
end
end Liouville.Residues
