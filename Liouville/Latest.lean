import Liouville.Lags

namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

theorem small_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

theorem product_error {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
    (mul_le_of_le_one_left (abs_nonneg _) hc)

namespace RemoteBias
variable {X : ℕ → ℕ} {S : StableWindows X} (B : RemoteBias S)
variable {I : Type} (t : I → ℕ)

theorem prod_bound (s : Finset I) (n j : ℕ) :
    |∏ i ∈ s, B.R n (j + t i)| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact small_mul (B.bound_R _ _) ih

theorem earlier_product {g l : ℕ} (s : Finset I) (h : ∀ i ∈ s, t i + g < l)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : Predictor g, (∀ j, |P.run j| ≤ 1) ∧ ∀ᶠ n in atTop,
      meanOn (X n) (fun j => |(∏ i ∈ s, B.R n (j+t i)) - P.run (j+l)|) < ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨⟨0,fun _ => 1⟩,by simp [Predictor.run],?_⟩
    filter_upwards [S.positive] with n hn
    simpa only [prod_empty,Predictor.run,sub_self,abs_zero,mean_const hn] using he
  | @insert i s hi ih =>
    have hp : 0 < ε/2 := by positivity
    obtain ⟨P,hP,hp'⟩ := B.earlier_factor (h i (mem_insert_self _ _)) hp
    obtain ⟨Q,hQ,hq'⟩ := ih (fun a ha => h a (mem_insert_of_mem ha)) hp
    refine ⟨P.times Q,fun j => by rw [Predictor.times_run]; exact small_mul (hP _) (hQ _),?_⟩
    filter_upwards [S.positive,hp',hq'] with n hn h1 h2
    have hh := add_lt_add h1 h2
    rw [add_halves,← mean_add] at hh
    refine lt_of_le_of_lt (mean_mono hn ?_) hh
    intro j _
    rw [prod_insert hi,Predictor.times_run]
    exact product_error (B.prod_bound t s n j) (hP _)

theorem latest_product {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ (l : ℕ) (s : Finset I) (t : I → ℕ),
      (∀ i ∈ s, t i + g < l) →
      ∀ᶠ n in atTop, |meanOn (X n) (fun j =>
        B.R n (j+l) * ∏ i ∈ s, B.R n (j+t i))| < ε := by
  have hp : 0 < ε/3 := by positivity
  filter_upwards [B.residual hp] with g hg
  intro l s v hv
  obtain ⟨P,hP,hq⟩ := B.earlier_product v s hv hp
  filter_upwards [S.positive,hg P hP,hq,uniform_shift S.grow l hp] with n hn hr hq' hs
  let f := fun j => B.R n j * P.run j
  let u := fun j => B.R n (j+l) * ∏ i ∈ s, B.R n (j+v i)
  have h1 := hs f (fun j => small_mul (B.bound_R _ _) (hP _))
  have h2 : |meanOn (X n) u - meanOn (X n) (fun j => f (j+l))| < ε/3 := by
    rw [← mean_sub]
    refine lt_of_le_of_lt ((mean_abs hn _).trans (mean_mono hn ?_)) hq'
    intro j _
    unfold u f
    rw [← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (B.bound_R _ _)
  change |meanOn (X n) f| < ε/3 at hr
  change |meanOn (X n) u| < ε
  rw [abs_lt] at h1 h2 hr ⊢
  constructor <;> linarith

theorem isolated_vertex [Fintype I] [DecidableEq I] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ (t : I → ℕ) (v : I), (∀ i, i ≠ v → t i + g < t v) →
      ∀ᶠ n in atTop, |meanOn (X n) (fun j => ∏ i, B.R n (j+t i))| < ε := by
  filter_upwards [B.latest_product (I := I) he] with g hg
  intro v i hi
  have h := hg (v i) (univ.erase i) v (fun a ha => hi a (mem_erase.mp ha).1)
  simp_rw [← mul_prod_erase _ _ (mem_univ i)]
  exact h

end RemoteBias
end
end Liouville.Residues
