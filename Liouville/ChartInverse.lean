import Liouville.OrbitCharts
namespace Liouville
open Filter Topology Finset Residues Residues.Cyclic
noncomputable section

/-- A fixed approximation schedule at all positive accuracies. -/
structure Approximation (eligible : OrbitCharts → Prop) where
  A : ℝ → OrbitCharts
  ok : ∀ ε : ℝ, 0 < ε → eligible (A ε)
  paths : ∀ ε : ℝ, 0 < ε → (A ε).paths.Nonempty
  K : ℝ → ℝ
  nonneg : ∀ ε : ℝ, 0 < ε → 0 ≤ K ε

namespace Approximation
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY
variable {eligible : OrbitCharts → Prop} (R : Approximation eligible)

def allowed (T : ℕ) (b : ℕ → Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g ∈ (R.A ε).family (R.K ε),
    ∑ i ∈ range T, |bitReal (b i)-g i|^2 ≤ T*ε^2

theorem tests : TestsIn (ChartClass eligible) R.allowed := by
  intro ε he
  refine ⟨(R.A ε).sequences (R.nonneg ε he),⟨R.A ε,R.ok ε he,_,R.nonneg ε he,rfl⟩,
    Eventually.of_forall fun T b hb => ?_⟩
  rcases hb with hb|rfl
  · obtain ⟨g,hg,ha⟩ := hb ε he
    refine ⟨g,hg,?_⟩
    have h := sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1:ℝ)) (fun i => |bitReal (b i)-g i|)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
    apply le_of_sq_le_sq _ (by positivity)
    exact (h.trans (mul_le_mul_of_nonneg_left ha (by positivity))).trans_eq (by ring)
  · obtain ⟨p,hp⟩ := R.paths ε he
    refine ⟨fun _ => 0,⟨p,hp,fun _ => 0,⟨by simp,?_⟩,rfl⟩,?_⟩
    · intro x y
      rw [sub_self,abs_zero]
      exact mul_nonneg (R.nonneg ε he) dist_nonneg
    · simp [bitReal]; positivity

end Approximation

def ChartInverse (k : ℕ) (eligible : OrbitCharts → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ R : Approximation eligible,
    ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ _ : NeZero N, N.Prime →
      10*k*T ≤ N → N ≤ 20*k*T → ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) →
      δ^(2^k) * cube k (pad T (fun _ => 1) : ZMod N → ℝ) < cube k (pad T f : ZMod N → ℝ) →
      ∃ b, R.allowed T b ∧ c*T ≤ |∑ i ∈ range T, Cyclic.indicator b i*f i|

theorem Residues.Cyclic.PrimeAsymptotics.modulus (pnt : PrimeAsymptotics) :
    ∀ᶠ H : ℕ in atTop, ∃ N : ℕ, H < N ∧ N ≤ 2*H ∧ N.Prime := by
  filter_upwards [(tendsto_order.mp pnt.1).1 0 zero_lt_one] with H h
  have hp : 0 < (intervalPrimes H).card := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at h
  obtain ⟨N,hN⟩ := card_pos.mp hp
  exact ⟨N,(in_interval.mp hN).1.1,(in_interval.mp hN).1.2,(in_interval.mp hN).2⟩

def DenseInput (k : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ W : ℕ, 0 < W ∧ ∀ᶠ L in atTop, IntervalUniform k L W t

theorem ChartInverse.first {k : ℕ} {eligible} (h : ChartInverse k eligible)
    (pnt : PrimeAsymptotics) (hk : 0 < k) (dense : DenseInput k) :
    FirstInputs k (TestsIn (ChartClass eligible)) := by
  refine ⟨dense,?_⟩
  intro W γ _ _ D hc
  obtain ⟨c,hc',R,hR⟩ := h D.δ D.hd
  have avail : ∀ᶠ M in atTop, Nonempty (InverseAt D M c (R.allowed (D.B*M))) := by
    have ht : Tendsto (fun M => D.B*M) atTop atTop :=
      tendsto_atTop_mono (fun M => Nat.le_mul_of_pos_left M D.pos) tendsto_id
    have hu : Tendsto (fun M => 10*k*(D.B*M)) atTop atTop :=
      tendsto_atTop_mono (fun M => Nat.le_mul_of_pos_left _ (by positivity : 0 < 10*k)) ht
    filter_upwards [ht.eventually hR,hu.eventually pnt.modulus,eventually_gt_atTop 0]
      with M hm hN hp
    obtain ⟨N,hl,hh,hn⟩ := hN
    have hT := Nat.mul_pos D.pos hp
    have h₁ : k ≤ 10*k*(D.B*M) := by
      exact (show k ≤ 10*k by omega).trans (Nat.le_mul_of_pos_right _ hT)
    have h₂ : D.B*M+k*(2*M) ≤ 10*k*(D.B*M) := by
      have h3 := Nat.mul_le_mul_right M D.large
      have h4 := Nat.le_mul_of_pos_left (D.B*M) hk
      nlinarith
    have h₃ : N ≤ 20*k*(D.B*M) := by linarith
    letI : NeZero N := ⟨hn.ne_zero⟩
    refine ⟨⟨N,inferInstance,hn,h₁.trans hl.le,h₂.trans hl.le,by rwa [hc],?_⟩⟩
    intro f hf hf'
    apply hm N inferInstance hn hl.le h₃ f hf
    apply lt_of_le_of_lt _ hf'
    apply mul_le_of_le_one_right (pow_nonneg D.hd.le _)
    apply Cyclic.cube_unit
    intro t
    unfold pad
    split <;> norm_num
  exact ⟨⟨R.allowed,c,hc',avail⟩,R.tests⟩

theorem disjunctive_of_charts (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LibraryInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_forecasts odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨ChartClass E,hi.first pnt (by omega) hd,hl⟩

end
end Liouville
