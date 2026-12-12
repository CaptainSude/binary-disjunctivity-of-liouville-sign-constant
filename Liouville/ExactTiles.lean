import Liouville.MissingWord
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {w : Fin k → Bit}

def keepLabel (p d : Label) : Label := if p = d then p else 0

theorem kept_mark {τ : ℝ} (ht : τ < 1/2) (p : ℝ) (d : Label) :
    markedSite (keepLabel (forecast τ p) d) = keptAt τ p d := by
  by_cases h : p < τ
  · have h' : ¬1-p < τ := by linarith
    fin_cases d <;> simp +decide [forecast,h,h',markedSite,keepLabel,keptAt,Residues.flag]
  by_cases h' : 1-p < τ <;>
    fin_cases d <;> simp +decide [forecast,h,h',markedSite,keepLabel,keptAt,Residues.flag]

theorem omitted_mark (p d : Label) :
    miss p (keepLabel p d) = omitted p d := by
  fin_cases p <;> fin_cases d <;> simp +decide [miss,omitted]

theorem error_mark {τ η : ℝ} (ht : 0 < τ) (ht' : τ < 1/2) (he : 0 < η)
    (hh : η < 1/2) (p a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (d : Label) :
    miss (forecast τ p) (keepLabel (forecast τ p) d) ≤
      omitted (forecast η a) d + η⁻¹*(2*τ + testFlag τ p*(a-p)) := by
  have h1 := mark_cost (p := p) ha.1 ht he (d = 2)
  have h2 := mark_cost (sub_nonneg.mpr ha.2) ht he (d = 1) (p := 1-p)
  have e (t z : ℝ) (h : t < 1/2) :
      omitted (forecast t z) d = Residues.flag (z < t ∧ d ≠ 2) + Residues.flag (1-z < t ∧ d ≠ 1) := by
    by_cases hz : z < t
    · have h' : ¬1-z < t := by linarith
      fin_cases d <;> simp +decide [omitted,forecast,hz,h',Residues.flag]
    by_cases h' : 1-z < t <;> fin_cases d <;> simp +decide [omitted,forecast,hz,h',Residues.flag]
  have splitFlag (q : Prop) (v : Label) :
      Residues.flag (q ∧ d ≠ v) = Residues.flag q - Residues.flag (q ∧ d = v) := by
    by_cases h : q <;> by_cases g : d = v <;> simp [Residues.flag,h,g]
  rw [omitted_mark,e _ _ ht',e _ _ hh,splitFlag (p < τ),splitFlag (1-p < τ)]
  unfold testFlag
  rw [inv_mul_eq_div]
  rw [sub_sub_sub_cancel_left] at h2
  simp only [div_eq_mul_inv,Residues.flag,Liouville.flag,Ne] at *
  linarith

namespace WindowCore
variable (A : WindowCore w)

def Q := predictions A.frozen.G A.τ
def exactTape : Marks := fun n j => keepLabel (A.Q n j) (A.frozen.tape n j)

theorem truthful : ExactMarks A.exactTape := by
  intro n j
  unfold exactTape keepLabel
  split
  next h => rw [h]; exact A.remote.d.valid _ _
  exact Or.inl rfl

theorem coverage (ht : A.τ < 1/2) (n : ℕ) :
    cover (A.X n) (A.exactTape n) = A.density n := by
  simp only [cover,exactTape,Q,predictions,kept_mark ht,density,meanOn]
  rfl

theorem approximation (pnt : PrimeAsymptotics) (hk : 0 < k) (ht : A.τ < 1/2)
    {r : ℝ} (hr : A.leakage + 2*k*A.τ/A.η < r) :
    ∀ᶠ n in atTop, k*diff (A.X n) (A.Q n) (A.exactTape n) < r := by
  let F := A.frozen
  have hg := selected_good pnt.dyadic hk w (half_pos A.hp)
  have htiles := A.family.projections A.grows hg A.remote
  have hdev := balanced_limit A.scale.pos A.grows hg (F.deviation A.τ) (F.dev_unit A.τ) (by
    filter_upwards [htiles] with n hn
    exact fun j => hn.some.orthogonal j (testFlag A.τ))
  have hlim := (((hdev.const_add (2*A.τ)).const_mul A.η⁻¹).const_mul (k:ℝ)).const_add A.leakage
  have he : A.leakage + (k:ℝ)*(A.η⁻¹*(2*A.τ+0)) < r := by
    convert hr using 1
    ring
  have hl := calibrated_leakage F.stable F.maximal F.pos A.he F.small F.predictor.A
    (F.predictor.past F.half F.continuity) (F.predictor.calibration A.η)
  filter_upwards [A.grows.eventually (eventually_ge_atTop 2),F.grows.eventually hl,
    (tendsto_order.mp hlim).2 r he] with n hx hn h
  have hm : 0 < mass (A.X n) (A.X n^2) := by linarith [harm_lower hx]
  let loss (j : ℕ) := omitted (forecast A.η (F.A n j)) (F.tape n j)
  have hloss : meanOn (A.X n) loss < F.ε := by
    rw [F.window n]
    exact hn
  have hbound : meanOn (A.X n) (fun j => miss (A.Q n j) (A.exactTape n j)) ≤
      meanOn (A.X n) (fun j => loss j + A.η⁻¹*(2*A.τ+F.deviation A.τ n j)) :=
    mean_mono hm fun j _ => error_mark A.ht ht A.he F.half (F.G n j) (F.A n j)
      (F.predictor.unit _ _) (F.tape n j)
  rw [mean_add,mean_mul,mean_add,mean_const hm] at hbound
  change diff (A.X n) (A.Q n) (A.exactTape n) ≤ _ at hbound
  have hk' := Nat.cast_nonneg (α := ℝ) k
  have hc : (k:ℝ)*F.ε + F.slack ≤ A.leakage := F.cost
  linarith [mul_le_mul_of_nonneg_left hbound hk',mul_le_mul_of_nonneg_left hloss.le hk',
    F.slack_pos]

end WindowCore

theorem missing_labels (odd : OddInput) (pnt : PrimeAsymptotics)
    {structured : TestClass} (inputs : FirstInputs k structured)
    (hk : 0 < k) (w : Fin k → Bit) {N : ℕ} (absent : ¬∃ n ≥ N, occurs w n)
    {r : ℝ} (hr : 0 < r) :
    ∃ A : WindowCore w, A.τ < 1/2 ∧ A.zeroEntropy ∧ structured A.family.allowed ∧ ExactMarks A.exactTape ∧
      ∀ᶠ n in atTop, 2-r < k*cover (A.X n) (A.exactTape n) ∧
        k*diff (A.X n) (A.Q n) (A.exactTape n) < r := by
  obtain ⟨A,_,ht,hz,hs,ha,hc⟩ := missing_forces odd pnt inputs hk w absent hr
  refine ⟨A,ht,hz,hs,A.truthful,?_⟩
  filter_upwards [hc,A.approximation pnt hk ht ha] with n hn hd
  rw [A.coverage ht]
  exact ⟨hn,hd⟩

end
end Liouville
