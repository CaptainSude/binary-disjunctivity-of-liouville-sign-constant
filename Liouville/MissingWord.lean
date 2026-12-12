import Liouville.Endpoint
import Liouville.Extraction

namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ}

/-- A class property can record uniform approximation by structured sequences.
The analytic input must produce one family for all widths at a fixed scale. -/
abbrev TestClass := (ℕ → (ℕ → Bool) → Prop) → Prop

structure FirstInputs (k : ℕ) (structured : TestClass) : Prop where
  dense : ∀ t : ℝ, 0 < t → ∃ W : ℕ, 0 < W ∧ ∀ᶠ L in atTop, IntervalUniform k L W t
  inverse : ∀ {W : ℕ} {γ : ℝ}, 0 < W → 0 < γ → ∀ D : TileScale k W γ,
    D.C = 20*k → ∃ R : Family D, structured R.allowed

def WindowCore.zeroEntropy {w : Fin k → Bit} (A : WindowCore w) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ a : ℕ in atTop, ∀ᶠ n in atTop,
    entropy (A.X n) ((A.X n)^2) (labels (A.frozen.tape n) a) ≤ a*e

theorem missing_forces (odd : OddInput) (pnt : PrimeAsymptotics)
    {structured : TestClass} (inputs : FirstInputs k structured)
    (hk : 0 < k) (w : Fin k → Bit) {N : ℕ} (absent : ¬∃ n ≥ N, occurs w n)
    {r : ℝ} (hr : 0 < r) :
    ∃ A : WindowCore w, A.rate = 0 ∧ A.τ < 1/2 ∧ A.zeroEntropy ∧
      structured A.family.allowed ∧ A.leakage + 2*k*A.τ/A.η < r ∧
      ∀ᶠ n in atTop, 2-r < k*A.density n := by
  obtain ⟨φ,hφ,⟨S⟩⟩ := remote_stage (X := fun n => n) tendsto_id
  let X := (fun n : ℕ => n) ∘ φ
  have hX : Tendsto X atTop atTop := hφ.tendsto_atTop
  have hfreq : Tendsto (fun n => frequency w (X n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hX.eventually (eventually_ge_atTop N)] with n hn
    exact (zero_of_absent w (fun n h e => absent ⟨n,h,e⟩) hn).symm
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let u := r/(8*k)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨η,hη,_,hh,ha,hc,_⟩ := S.choose_threshold hu (by norm_num : (0:ℝ) < 1)
  let τ := min (r*η/(16*k)) (1/4)
  have ht : 0 < τ := by unfold τ; positivity
  have hhalf : τ < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hτ : 2*k*τ/η ≤ r/8 := by
    rw [div_le_iff₀ hη]
    have h := (le_div_iff₀ (by positivity : 0 < 16*(k:ℝ))).mp
      (show τ ≤ r*η/(16*k) from min_le_left _ _)
    linarith
  let ε := r*τ^k/16
  have he : 0 < ε := by unfold ε; positivity
  have hε : (0+0+ε+ε)/τ^k = r/8 := by
    rw [div_eq_iff (by positivity : τ^k ≠ 0)]
    unfold ε
    ring
  obtain ⟨W,hw,hd⟩ := inputs.dense ((ε/48)/(20*k:ℝ)^2) (by positivity)
  obtain ⟨D,hD⟩ := scale_exists hk hw (half_pos he) (20*k) (by positivity)
  obtain ⟨R,hR⟩ := inputs.inverse hw (half_pos he) D hD
  have hcost : k*u + r/8 ≤ r/4 := by
    unfold u
    apply le_of_eq
    field_simp
    ring
  let remote : RemoteSource k X W η (r/4) :=
    ⟨hw,X,S.stable,id,tendsto_id,fun _ => rfl,S.d,S.maximal,u,hu,ha,hh,S.predictor,hc,
      r/8,hcost,by positivity⟩
  let A : WindowCore w :=
    ⟨X,hX,0,hfreq,τ,η,ε,ht,hη,he,r/4,W,remote,hd,D,R⟩
  refine ⟨A,rfl,hhalf,S.rate,hR,?_,A.lower odd pnt hk ?_⟩
  · change r/4 + 2*k*τ/η < r
    linarith
  · change (0+0+ε+ε)/τ^k + r/4 + 2*k*τ/η < r
    linarith

end
end Liouville
