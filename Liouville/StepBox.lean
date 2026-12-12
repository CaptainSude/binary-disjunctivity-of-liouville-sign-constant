import Liouville.Eliminate
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

def intervalAvg (L : ℕ) (f : ℤ → ℝ) := (∑ i ∈ range L, f i) / L

theorem interval_shift_nat (L r : ℕ) {f : ℤ → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    |intervalAvg L (fun i => f (i+r)) - intervalAvg L f| ≤ 2*r/L := by
  unfold intervalAvg
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := sum_range_add (fun i : ℕ => f i) r L
  rw [Nat.add_comm r L,sum_range_add] at he
  simp only [Nat.cast_add,add_comm (r:ℤ)] at he
  have hb (a : ℤ) : |∑ i ∈ range r, f (a+i)| ≤ r := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := range r) fun i _ => hf (a+i)
  have h0 := hb 0
  simp only [zero_add] at h0
  rw [abs_le] at h0 ⊢
  have h1 := abs_le.mp (hb L)
  constructor <;> linarith

theorem interval_shift (L : ℕ) (r : ℤ) {f : ℤ → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    |intervalAvg L (fun i => f (i+r)) - intervalAvg L f| ≤ 2*r.natAbs/L := by
  rcases le_total 0 r with h|h
  · simpa only [Int.natCast_natAbs,abs_of_nonneg h] using interval_shift_nat L r.natAbs hf
  have he := interval_shift_nat L r.natAbs (f := fun i => f (i+r)) (fun i => hf _)
  rw [abs_sub_comm]
  simpa only [Int.natCast_natAbs,abs_of_nonpos h,neg_add_cancel_right] using he

def boxMean (x L : ℕ) (f : ℕ × ℤ → ℝ) :=
  intervalAvg L (fun i => meanOn x (fun j => f (j,i)))

def boxProb (x L : ℕ) (hx : 0 < mass x (x^2)) (hl : 0 < L) : ProbMean (ℕ × ℤ) where
  E := {
    toFun := boxMean x L
    map_add' := by
      intro f g
      simp only [boxMean,intervalAvg,Pi.add_apply,mean_add,sum_add_distrib,add_div]
    map_smul' := by
      intro c f
      simp only [boxMean,intervalAvg,Pi.smul_apply,smul_eq_mul,mean_mul,← mul_sum,
        RingHom.id_apply,mul_div_assoc] }
  mono := by
    intro f g h
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    exact mean_mono hx (fun j _ => h (j,i))
  one := by
    change boxMean x L (fun _ => 1) = 1
    have hp : 0 < (L:ℝ) := by exact_mod_cast hl
    simp [boxMean,intervalAvg,mean_const hx,hp.ne']

variable {X L : ℕ → ℕ}

def originBox (hx : Tendsto X atTop atTop) (_hl : Tendsto L atTop atTop) :
    Origin X (ℕ × ℤ) where
  pos := Prod.fst
  M n := boxProb (max 2 (X n)) (max 1 (L n))
    (lt_of_lt_of_le (by norm_num) (harm_lower (le_max_left _ _))) (by omega)
  marginal := by
    filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
    intro f
    have hp : 0 < ((max 1 (L n) : ℕ) : ℝ) := by positivity
    change boxMean (max 2 (X n)) (max 1 (L n)) _ = _
    simp [boxMean,intervalAvg,max_eq_right hn]
    field_simp

theorem box_eventual (hx : Tendsto X atTop atTop) (hl : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop, ∀ f, ((originBox hx hl).M n).E f = boxMean (X n) (L n) f := by
  filter_upwards [hx.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop 1)] with n hn hm
  intro f
  change boxMean (max 2 (X n)) (max 1 (L n)) f = _
  rw [max_eq_right hn,max_eq_right hm]

theorem interval_error {N : ℕ} (hp : 0 < N) {f h : ℤ → ℝ} {ε : ℝ}
    (he : ∀ i, |f i - h i| ≤ ε) : |intervalAvg N f - intervalAvg N h| ≤ ε := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hp
  unfold intervalAvg
  rw [← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm ε] using sum_le_sum (s := range N) (fun i _ => he i)

theorem box_translate (hx : Tendsto X atTop atTop) (hl : Tendsto L atTop atTop)
    (r : ℕ) (s : ℤ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : ℕ × ℤ → ℝ, (∀ z, |f z| ≤ 1) →
    |((originBox hx hl).M n).E (fun z => f (z.1+r,z.2+s)) -
      ((originBox hx hl).M n).E f| < ε := by
  have hp : 0 < ε/2 := by positivity
  have ht : Tendsto (fun n => 2*(s.natAbs:ℝ)/(L n:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hl).const_div_atTop _
  filter_upwards [box_eventual hx hl,hx.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop 1),uniform_shift hx r hp,
    (tendsto_order.mp ht).2 _ hp] with n hn hn' hm hs h
  intro f hf
  rw [hn,hn]
  let F := fun i : ℤ => meanOn (X n) (fun j => f (j,i))
  have hpos : 0 < mass (X n) ((X n)^2) := lt_of_lt_of_le (by norm_num) (harm_lower hn')
  have hb (i) : |F i| ≤ 1 := by
    refine (mean_abs hpos _).trans ?_
    exact (mean_mono hpos (g := fun _ => 1) (fun j _ => hf (j,i))).trans_eq (mean_const hpos _)
  have h1 := (interval_shift (L n) s hb).trans_lt h
  have h2 := interval_error hm (f := fun i => meanOn (X n) (fun j => f (j+r,i+s)))
    (h := fun i => F (i+s)) (ε := ε/2)
    (fun i => (hs (fun j => f (j,i+s)) (fun j => hf _)).le)
  exact (abs_sub_le _ (intervalAvg (L n) (fun i => F (i+s))) _).trans_lt
    ((add_lt_add_of_le_of_lt h2 h1).trans_eq (add_halves ε))

end
end Liouville.Residues
